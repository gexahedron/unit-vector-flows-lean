# Cylindrical repair 2: inactive controller candidate

This candidate validates the exact repaired proof `4039a3e9cb05f9c1acd54f50a9dd1755543e23c2`, a direct child of `7271c1d17b0f91810d5ff93eed3e5f8b83171700`. The planning base remains `5ceb6c9142e135eea4224b002142c639a39c1206`; checkout depth is four. All five fresh roots, the exhaustive audit, contribution manifest, parser, compiler controls and resource limits are preserved.

The proof contains exactly the independently reviewed two-line repair: replace the deprecated zero-evaluation alias and pin the existing core-model theorem's carrier to the original model space. This controller does not claim that Lean has accepted those changes.

## Reusing actual progress

The proposed donor is the original terminal failed cylindrical run `48714277599/1`, job `149744844229`, orchestrated by `c556da5daa3406c1d71664de6b1bb405945ecbc9` over proof `7271c1d17b0f91810d5ff93eed3e5f8b83171700`. Its save, package and checkpoint upload steps succeeded. The actual unique production pack record binds a 3,243,181,769-byte tar with SHA256 `fbe5c901904b06e472d760337370788ddf494d128f02c9bc51fbcd5a80a3fc8e` and 91,461 inventory files. Artifact `16487708666` is the 3,243,182,127-byte ZIP with SHA256 `4aabe60d4a7c4df9115d24d8c72873dabb42e387acfd1fcca41efe1faec4c0dd`.

The exact original full job was read internally and hashed; its original printed plan and index were independently recovered and matched their hashes. Only the bounded derived provenance and the one pack record appear here. Full job, index, plan and archive bytes are not publication entries. No archive was downloaded or inspected. The unchanged runtime authentication, full-inventory restore and exact restored-plan-source checks remain mandatory. The old donor's directory basename was not printed, so the archive expectation is explicitly conditional on those checks.

All seven donor and consumer control files now match, including default workflow SHA256 `e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599`. The two explicit control maps and every authentication condition remain in the workflow.

## Review material

`workflow.yml` and `BASELINE-WORKFLOW.yml` are the complete candidate and immutable c556 baseline. `SOURCE-DIFF.patch` shows all 56 changed lines. `substitutions.json` records 26 groups at 56 original/candidate offsets and whole-file forward/reverse checks. `BINDING.json` pins the proof, all source/control inputs, manifest, parser and intended trigger. `DONOR-PROVENANCE.json` records the terminal API hashes, unique actual pack, source-plan binding and unchanged admission rules.

The native workspace is offline. Textual reconstruction and full public byte/hash checks passed; no YAML parser, shell, Python, Lean or Lake execution is claimed. The controller remains inactive until root independently reviews these exact bytes and current donor metadata.
