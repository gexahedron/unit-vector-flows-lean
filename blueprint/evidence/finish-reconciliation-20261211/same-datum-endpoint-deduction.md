# Exact same-datum Hamiltonian application

Choose the outgoing ordinary endpoint as `chordFinalFrameData P`, with actual lower brane `chordFinalLower P L0`, upper brane L1, `chordFinalFrameBranes P hω β0 β1`, and the same original installed character. These choices precede the compact outgoing comparison and are deterministic transforms of the same P, not an independent regular selection.

`HamiltonianImageStripCarriers.lean` supplies the exact full-chord map and native strip/moduli/isolated homeomorphisms. `HamiltonianImageNativeCounts.chordFinalFrameModuli_evaluation` (line 56), `chordFinalFrameIsolatedCount_eq` (line 94) and `chordFinalFrameCountMatrix_eq` (line 151) apply directly to those original branes and character on the compact simply connected sphere product. No cylindrical-pair identification is a hypothesis of these same-datum formulas.

Let g be the derived endpoint gauge, χ the original unit-valued character, and A=diag(χ(-g)). The actual finite weighted count formula gives d0=A s A^-1 after canonical chord relabelling. `nativeBraneGaugeDiagonal_cancel` gives the inverse. Consequently J=A obeys d0 J=J s. No operator-square identity is used. The existing retracted endpoint consumes this transport and the actual compact/moving maps.

The physical boundary-pair equality with the actual outgoing compact comparison remains `cylindrical-comparison--identify-end-complexes` (Open). Matching the actual selected installed branes/caps/character with the canonical transported readback remains in the explicit `compact-comparisons--autonomous-weights` (Open). Thus canonical native transport and its generic gauge law add no independent Open action. They do not prove either selected geometric attachment.

The general time-dependent change of variables is phi_1 composed with phi_t^-1, not phi_(1-t). The manuscript uses that exact formula. All cited sources are unchanged; no new Lean execution is claimed.
