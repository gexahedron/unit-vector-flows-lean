# Same retained compact-tube recovery on both whole half-strips

Status: uncompiled research source; no controller or production activation.

This proposal fills the native recovery step identified in the compact nonzero-H frontier note at parent 47105d1a. It uses the exact compact tube retained by `FixedSphereProductReadoutGeometry C`, and proves local physical recovery in the original `C.tube` with a full first-jet estimate on both actual endpoint half-strips. One recovery and bound precede the neck length. The original spatial radius, weight, branes, endpoint maps, family and preglue are retained.

The construction calls the existing native point-recovery theorem at the original spatial radius, then applies the regional finite fibre-difference estimate to the retained physical features. It composes this with the existing arbitrary-Hamiltonian ambient estimates; it does not set the Hamiltonian to zero. The original retained equality `v.map = u.map` is the only endpoint identification.

The three public theorems and one public coordinate definition are in `JainFirst/Pairwise/NativeRetainedCompactHalfStripRecovery.lean`. One private smoothness helper is included. Exact source and primary API pins, the input comparison, proof scope and remaining coefficient/trace obligations are in PROVENANCE.json. Generated declarations must be inventoried by a future actual-origin audit; none are predicted here.

The current-neck off-centre coefficient comparison, including both nonzero-residual reader corrections, remains separate. This proposal neither constructs a global recovered weighted state nor proves a current-neck inverse or phase normalization. Native execution was unavailable; formal elaboration remains pending.
