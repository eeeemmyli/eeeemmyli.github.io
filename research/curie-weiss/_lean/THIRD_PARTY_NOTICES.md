# Third-party dependencies and attribution

Lean 4 and Mathlib are external dependencies, not vendored source trees. Their original licenses and notices remain applicable. Consult the upstream LICENSE files and every package recorded in `lake-manifest.json`.

* Lean 4: <https://github.com/leanprover/lean4/tree/v4.36.0>.
* Mathlib: <https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842>.

The release export does not itself establish original authorship or third-party provenance for every pre-existing proof fragment. The project author retains copyright and has not selected a public reuse license. Dependency licenses do not license the project or the separate manuscript.

The verification utility `scripts/KernelReplayBatch.lean` invokes Lean's kernel replay interface. Lean 4's installed Apache 2.0 license is reproduced in [licenses/Lean-LICENSE.txt](licenses/Lean-LICENSE.txt) for attribution. It does not select a license for the project-specific mathematical sources.
