# Accepted prerequisite baseline for the central cutoff package

This baseline is a direct child of accepted geometry proof eef58a648dac0e91197484fffa725110bcd1be75. It adds only the unchanged, already accepted ExactCentralCutoffs source from accepted comparison proof 186535f42dd220a4ef9715283ddbd906f8a5deed and two provenance documents. Existing Lean files, manifests, compiler controls, workflows and other repository content are preserved.

The scalar cutoff has exactly four project modules in its import closure. Its three inherited modules are byte-identical in the accepted geometry and comparison sources. Every source was read from its immutable Git object and checked by full bytes, SHA256 and Git blob ID. The precise modules and canonical closure digest are in PROVENANCE.json.

The subsequent contribution's comparison base therefore covers the accepted cutoff explicitly. All thirteen central/state/uniform-frame implementation owners and the audit are added only after this baseline: all fourteen new Lean roots remain freshly covered. The state owners retain fresh coverage even if their separate lane has subsequently passed. No pending uniform-frame owner is inherited as accepted.

This is source preparation, not a new compiler receipt. It creates no workflow, activates no build and does not close the original breaking sliced-inverse action.
