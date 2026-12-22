#!/usr/bin/env python3
"""Fresh project-source compilation, exact public ABI and axiom checks,
complete compiled-data dependency inventory, and strict kernel replay.
Uses pinned read-only non-project dependency caches; performs no network setup.
The verifier is POSIX (fcntl); Lean sources and Lake pins are platform-independent.
"""
from pathlib import Path
import argparse,fcntl,hashlib,json,os,re,shutil,subprocess,tempfile,time
ROOT=Path(__file__).resolve().parents[1]
PIN='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
SUFFIXES=('.olean','.olean.server','.olean.private','.ir','.ir.sig')
CACHE_PREFIXES={'LeanIR','LakeMain','Leanc','Mathlib','Batteries','Aesop','Qq','ProofWidgets','LeanSearchClient','Plausible','ImportGraph','Cli','Lean','Std','Init','Lake'}
def sha(p):
 h=hashlib.sha256()
 with p.open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def source_code(s):
 out=[];i=0;depth=0;quoted=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:out.append('\n'if s[i]=='\n'else' ');i+=1
  elif quoted:
   if s[i]=='\\':out.extend('  ');i+=2
   else:
    if s[i]=='"':quoted=False
    out.append('\n'if s[i]=='\n'else' ');i+=1
  elif s.startswith('/-',i):out.extend('  ');depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);j=len(s)if j<0 else j;out.extend(' '*(j-i));i=j
  elif s[i]=='"':quoted=True;out.append(' ');i+=1
  else:out.append(s[i]);i+=1
 assert depth==0 and not quoted,'Unterminated source comment/string'
 return ''.join(out)
def imports(p):
 return re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)',source_code(p.read_text()))
def cache_files(p):
 for q in sorted(p.rglob('*')):
  rel=q.relative_to(p)
  if q.is_file() and str(q).endswith(SUFFIXES) and rel.parts[0].split('.')[0] in CACHE_PREFIXES:
   yield q

def snapshot(p):return {str(q.relative_to(p)):sha(q)for q in cache_files(p)}
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--sysroot',type=Path);ap.add_argument('--dependency-root',type=Path,action='append',default=[]);ap.add_argument('--plan-only',action='store_true');ap.add_argument('--skip-kernel',action='store_true',help='Diagnostic only; never yields full verification status');a=ap.parse_args();out=a.output.expanduser().resolve();assert not out.exists()and not out.is_relative_to(ROOT),'Use a new output directory outside the repository'
 assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0';lock=json.loads((ROOT/'lake-manifest.json').read_text());assert next(z for z in lock['packages']if z['name']=='mathlib')['rev']==PIN
 manifest=json.loads((ROOT/'verification/declarations.json').read_text());theorems=manifest['declarations'];assert theorems and len({z['name']for z in theorems})==len(theorems);assert all(z['kind'] in ['theorem','definition'] and isinstance(z['level_params'],list) and z['type_sha256'] for z in theorems)
 roots=json.loads((ROOT/'verification/roots.json').read_text())['roots'];assert roots and len(set(roots))==len(roots)
 frozen=json.loads((ROOT/'verification/frozen_public_files.json').read_text());assert len(frozen)==25
 sources=json.loads((ROOT/'verification/sources.json').read_text());actual={str(p.relative_to(ROOT))for p in(ROOT/'CurieWeiss').rglob('*.lean')}|{str(p.relative_to(ROOT))for p in(ROOT/'Examples').rglob('*.lean')}|{str(p.relative_to(ROOT)) for p in (ROOT/'Examples').rglob('*.lean')}|{p.name for p in ROOT.glob('*.lean')};assert set(sources)==actual
 for rel,h in sources.items():
  p=ROOT/rel;assert not p.is_symlink()and sha(p)==h,'Source identity changed: '+rel
  code=source_code(p.read_text());assert not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool)\b|(?m:^\s*constant\b)',code),'Forbidden proof construct: '+rel
 for z in theorems:assert sha(ROOT/z['path'])==z['source_sha256']
 for path,h in frozen.items():assert path in sources and sha(ROOT/path)==h,'Frozen author-approved bytes changed: '+path
 order=[];active=set();done=set();edges={}
 def visit(m):
  if m in done:return
  assert m not in active,'Import cycle'
  p=ROOT/(m.replace('.','/')+'.lean');assert p.is_file(),m;active.add(m);edges[m]=imports(p)
  for n in edges[m]:
   if n=='CurieWeiss'or n.startswith('CurieWeiss.')or n=='Examples'or n.startswith('Examples.'):visit(n)
  active.remove(m);done.add(m);order.append(m)
 for root in roots:visit(root)
 assert set(sources)=={m.replace('.','/')+'.lean'for m in order}
 out.mkdir(parents=True);configs={p:sha(ROOT/p)for p in ['lean-toolchain','lakefile.toml','lake-manifest.json']};save(out/'PLAN.json',dict(modules=order,imports=edges,source_hashes=sources,config_hashes=configs,public_theorems=[z['name']for z in theorems]))
 if a.plan_only:print(out/'PLAN.json');return
 sysroot=a.sysroot.resolve()if a.sysroot else Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip()).resolve();lean=sysroot/'bin/lean';version=subprocess.check_output([str(lean),'--version'],text=True).strip();assert re.search(r'\bversion 4\.36\.0\b',version)
 deps=a.dependency_root or [Path(p)for p in os.environ.get('LEAN_PATH','').split(os.pathsep)if p];deps=list(dict.fromkeys([p.resolve()for p in deps]+[sysroot/'lib/lean']));assert len(deps)>1,'Supply external dependency roots, or run through lake env';assert all(p.is_dir()and not out.is_relative_to(p)and not p.is_relative_to(out)for p in deps)
 tool_hashes={p:sha(ROOT/p)for p in ['scripts/verify.py','scripts/KernelReplayBatch.lean','verification/declarations.json','verification/sources.json','verification/roots.json','verification/frozen_public_files.json','scripts/ProjectInventory.lean']};view=out/'objects';view.mkdir();records=[];started=time.time();state='FAILED';before={};env=os.environ.copy();env.update(LEAN_SYSROOT=str(sysroot),LEAN_PATH=str(view),PATH=str(lean.parent)+os.pathsep+env.get('PATH',''))
 for k in ['LEAN_OPTS','LEAN_ARGS','LEAN_SETUP']:env.pop(k,None)
 for k in ['LEAN_SRC_PATH','LEAN_EXTRA_PATH']:env.pop(k,None)
 assert not (sysroot/'lib/lean/CurieWeiss').exists() and not (sysroot/'lib/lean/CurieWeiss.olean').exists(),'Project artifacts found in toolchain root'
 def execute(tag,cmd,stdin=None):
  log=out/(tag+'.log');t=time.time()
  with log.open('w')as f:q=subprocess.run(cmd,cwd=ROOT,env=env,input=stdin,text=True,stdout=f,stderr=subprocess.STDOUT)
  r=dict(tag=tag,command=cmd,exit_code=q.returncode,seconds=time.time()-t,log_sha256=sha(log));records.append(r);save(out/(tag+'.json'),r);print(tag,q.returncode,flush=True);assert q.returncode==0,'Check failed; see '+str(log);return log
 with open(Path(tempfile.gettempdir())/'curie_weiss_public_verification.lock','a')as lk:
  fcntl.flock(lk,fcntl.LOCK_EX)
  for p in deps:before[str(p)]=snapshot(p)
  save(out/'EXTERNAL_BEFORE.json',before)
  for dep in deps:
   for p in cache_files(dep):
    rel=p.relative_to(dep);q=view/rel
    assert rel.parts[0].split('.')[0] not in ['CurieWeiss','Examples']
    if q.exists()or q.is_symlink():
     assert sha(q)==sha(p),'Conflicting dependency object overlays: '+str(rel)
     continue
    q.parent.mkdir(parents=True,exist_ok=True);q.symlink_to(p.resolve())
  assert not (view/'CurieWeiss').exists() and not (view/'CurieWeiss.olean').exists(),'Project prefix was not initially empty' 
  try:
   for i,m in enumerate(order):
    rel=m.replace('.','/')+'.lean';assert sha(ROOT/rel)==sources[rel];obj=view/(m.replace('.','/')+'.olean');assert not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True);log=execute('build_%03d'%i,[str(lean),'-o',str(obj),rel]);assert "declaration uses 'sorry'" not in log.read_text(), 'Implicit proof hole warning'
    assert all(Path(str(obj)[:-6]+s).is_file()for s in SUFFIXES)
   code='module\nimport Lean\n'+''.join('import all '+m+'\n'for m in order)+'\nopen Lean\n'
   for z in theorems:
    code+='#print axioms '+z['name']+'\n'
    code+='''run_elab do
  let ci ← getConstInfo `'''+z['name']+'''
  let kind := if ci.isTheorem then "theorem" else (match ci with | .defnInfo _ => "definition" | _ => "other")
  unless kind != "other" do throwError "Unexpected declaration kind"
  if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial public root"
  let ax ← collectAxioms ci.name
  unless ax.all (fun n => n == `propext || n == `Classical.choice || n == `Quot.sound) do throwError "Unauthorized transitive axiom"
  let val := if kind == "definition" then
    match ci.value? (allowOpaque := true) with
      | some v => reprStr v
      | none => ""
    else ""
  let row := Json.mkObj [("name",toJson ci.name.toString),("kind",toJson kind),("level_params",toJson (ci.levelParams.map Name.toString)),("type",toJson (reprStr ci.type)),("value",toJson val),("axioms",toJson (ax.map Name.toString))]
  logInfo m!"{row.compress}"
'''
   save(out/'AUDIT_INPUT.json',dict(lean_input=code));log=execute('types_axioms_dependencies',[str(lean),'--stdin'],code);rows=[]
   for line in log.read_text().splitlines():
    if line.startswith('{'):
     r=json.loads(line)
     if 'name'in r:rows.append(r)
   by={r['name']:r for r in rows};assert len(rows)==len(by)==len(theorems) and set(by)=={z['name']for z in theorems}
   for z in theorems:
    row=by[z['name']];assert row['kind']==z['kind'] and row['level_params']==z['level_params'],'Declaration kind/universe mismatch: '+z['name']
    assert hashlib.sha256(row['type'].encode()).hexdigest()==z['type_sha256'],'Exact public type mismatch: '+z['name']
    if z['kind']=='definition':assert z['value_sha256'] and hashlib.sha256(row['value'].encode()).hexdigest()==z['value_sha256'],'Literal definition term mismatch: '+z['name']
   save(out/'DECLARATIONS.json',dict(public_type_identity=True,declarations=rows))
   # Full original data tables supply the actual project dependency graph.
   invlog=execute('full_project_inventory',[str(lean),'--run',str(ROOT/'scripts/ProjectInventory.lean'),*order])
   ir=[json.loads(line) for line in invlog.read_text().splitlines() if line.startswith('{')]
   moduleRows=[x for x in ir if x['category']=='MODULE'];constantRows=[x for x in ir if x['category']=='CONSTANT']
   assert [x['module'] for x in moduleRows]==order
   byconst={x['name']:x for x in constantRows};assert len(byconst)==len(constantRows)
   assert not any('sorryAx' in x['all_dependencies'] for x in constantRows)
   closures={}
   for z in theorems:
    root=z['name'];assert root in byconst
    seen=set();todo=[root];boundary=set()
    while todo:
     n=todo.pop()
     if n in seen:continue
     seen.add(n)
     for dep in byconst[n]['all_dependencies']:
      if dep in byconst:todo.append(dep)
      else:boundary.add(dep)
    assert not any('CurieWeiss.' in n for n in boundary), 'Missing project constant boundary'
    closures[root]=dict(project_constants=sorted(seen),external_boundary_constants=sorted(boundary))
   save(out/'PROJECT_INVENTORY.json',dict(constants=constantRows,modules=moduleRows,root_closures=closures))
   # Cached equation theorems may be serialized identically in multiple files.
   # Keep every occurrence inside one replay group, then the unchanged strict
   # driver can reject any target already present in its trusted import base.
   first={};last={};forbiddenCuts=set()
   for i,row in enumerate(moduleRows):
    for n in row['names']:first.setdefault(n,i);last[n]=i
   for n,a0 in first.items():forbiddenCuts.update(range(a0+1,last[n]+1))
   groups=[];start=0
   while start<len(order):
    stop=min(start+16,len(order))
    while stop<len(order) and stop in forbiddenCuts:stop+=1
    groups.append(order[start:stop]);start=stop
   assert [x for group in groups for x in group]==order
   save(out/'KERNEL_PLAN.json',dict(groups=groups,nominal_batch_modules=16,cached_constant_spans_respected=True,driver_sha256=sha(ROOT/'scripts/KernelReplayBatch.lean')))
   replay=[];runner=ROOT/'scripts/KernelReplayBatch.lean'
   if not a.skip_kernel:
    for i,group in enumerate(groups):
     log=execute('kernel_%03d'%i,[str(lean),'--run',str(runner),*group]);lines=log.read_text().splitlines()
     for m in group:assert sum(line.startswith('kernel accepted explicit '+m+' (') for line in lines)==1,'Missing/duplicate replay receipt: '+m
     replay.extend(group)
    assert replay==order
   state='BUILD_AUDIT_KERNEL_COMPLETE'if not a.skip_kernel else 'BUILD_AUDIT_ONLY_KERNEL_NOT_RUN'
  finally:
   ext_unchanged=all(snapshot(p)==before[str(p)]for p in deps);src_unchanged=all(sha(ROOT/p)==h for p,h in sources.items())and all(sha(ROOT/p)==h for p,h in configs.items());outputs={str(p.relative_to(view)):sha(p)for p in view.rglob('*')if p.is_file()and not p.is_symlink()};tools_unchanged=all(sha(ROOT/p)==h for p,h in tool_hashes.items());state=state if ext_unchanged and src_unchanged and tools_unchanged else 'FAILED_INTEGRITY';save(out/'RESULT.json',dict(state=state,scope='Exact source-model stochastic public roots and retained deterministic roots; broader independently defined Ito convention not claimed',modules=order,public_declaration_count=len(theorems),public_theorem_count=sum(z['kind']=='theorem'for z in theorems),public_definition_count=sum(z['kind']=='definition'for z in theorems),all_owned_constants_inventoried=(len(constantRows) if 'constantRows' in locals() else None),kernel_accepted=replay if 'replay'in locals()else[],source_hashes=sources,config_hashes=configs,outputs=outputs,records=records,external_caches_unchanged=ext_unchanged,source_and_config_unchanged=src_unchanged,verification_tools_unchanged=tools_unchanged,tool_hashes=tool_hashes,lean_binary_sha256=sha(lean),lean_version=version,mathlib_revision=PIN,external_cache_revision_origin_independently_verified=False,normal_lake_source_bootstrap_tested=False,project_objects_initially_empty=True,old_project_object_roots_excluded=True,seconds=time.time()-started));assert ext_unchanged and src_unchanged and tools_unchanged,'Source, verification tool or dependency cache changed'
 print('Verification complete:',state,flush=True)
if __name__=='__main__':main()
