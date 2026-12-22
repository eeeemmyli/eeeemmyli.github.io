#!/usr/bin/env python3
"""Check the source-only review tree and optional completed verification receipt."""
from pathlib import Path
import argparse,hashlib,json,re,runpy,os
ROOT=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def release_files():
 for directory,dirs,files in os.walk(ROOT):
  dirs[:]=[d for d in dirs if d not in ['.git','.lake','__pycache__']]
  for name in files:
   if name!='.DS_Store':yield Path(directory)/name
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--require-verified',action='store_true');ap.add_argument('--require-manifest',action='store_true');a=ap.parse_args()
 lib=runpy.run_path(str(ROOT/'scripts/verify.py'),run_name='release_verifier_library');mask=lib['source_code']
 src=json.loads((ROOT/'verification/sources.json').read_text());frozen=json.loads((ROOT/'verification/frozen_public_files.json').read_text());decl=json.loads((ROOT/'verification/declarations.json').read_text())['declarations']
 actual={str(p.relative_to(ROOT)) for p in (ROOT/'CurieWeiss').rglob('*.lean')}|{str(p.relative_to(ROOT)) for p in (ROOT/'Examples').rglob('*.lean')}|{p.name for p in ROOT.glob('*.lean')}
 assert set(src)==actual and len(src)==540 and len(frozen)==25 and len(decl)==51
 for rel,h in src.items():
  p=ROOT/rel;assert p.is_file() and not p.is_symlink() and sha(p)==h
  code=mask(p.read_text());assert code.lstrip().startswith('module')
  assert not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|partial|run_elab|run_cmd|run_tac|initialize|builtin_initialize)\b',code),('FORBIDDEN_MATH_SOURCE',rel)
 for rel,h in frozen.items():assert sha(ROOT/rel)==h
 assert sum(z['kind']=='theorem' for z in decl)==50 and sum(z['kind']=='definition' for z in decl)==1
 assert len({z['name'] for z in decl})==51
 private=[];bad=[]
 for p in release_files():
  rel=str(p.relative_to(ROOT));assert not p.is_symlink(),('SOURCE_SYMLINK',rel)
  if p.name.endswith(('.olean','.olean.server','.olean.private','.ir','.ir.sig','.ilean','.trace','.pyc','.o','.dylib','.so')):bad.append(rel)
  if p.suffix in ['.lean','.py','.md','.json','.toml']:
   text=p.read_text()
   if re.search(r'/(?:Users|home)/[A-Za-z0-9_.-]+/|/private/(?:tmp|var)/',text):private.append(rel)
   if p.suffix=='.md':assert not re.search(r'\\(?:operatorname|DeclareMathOperator|newcommand)\b',text),('UNSUPPORTED_MARKDOWN_MATH',rel)
 assert not private,('PRIVATE_PATHS',private);assert not bad,('EXCLUDED_ARTIFACTS',bad)
 coverage=json.loads((ROOT/'THEOREM_COVERAGE.json').read_text());assert coverage['all_manuscript_assertions_formally_covered'] is False
 assert any(x['id']=='C1_GENERIC_INITIAL_EXPECTATION' for x in coverage['source_coverage_caveats'])
 if a.require_verified:
  r=json.loads((ROOT/'verification/RESULT.json').read_text());assert r['state']=='BUILD_AUDIT_KERNEL_COMPLETE' and r['source_module_count']==540 and r['kernel_module_count']==540 and r['public_declaration_count']==51
  assert r['source_config_tools_unchanged'] and r['dependency_caches_unchanged'] and r['old_project_objects_excluded']
 if a.require_manifest:
  m=json.loads((ROOT/'SHA256-MANIFEST.json').read_text());files={str(p.relative_to(ROOT)):sha(p) for p in release_files() if p.name!='SHA256-MANIFEST.json'};assert m['files']==files
 print(json.dumps(dict(state='RELEASE_TREE_CHECK_PASS',mathematical_sources=540,selected_public_declarations=51,theorems=50,literal_definitions=1,frozen_files=25,source_coverage_caveats=1,verified_receipt_checked=a.require_verified,whole_file_manifest_checked=a.require_manifest)))
if __name__=='__main__':main()
