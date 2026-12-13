# Recovery on both moving end tails

This verifies Quadradot’s argument in [#478](https://github.com/gexahedron/unit-vector-flows-lean/pull/478). I made the types of the moving families and the dependent strip explicit, corrected the transport of the two residual terms and checked the actual length and map in both signs against the original tail. The three public conclusions were checked separately.

The restored joint solution at the original weight has increment σ. The equation is read in the shifted tube at T₀ + σ, using the same state and the same bounded evaluation in the tube. Its weak form holds almost everywhere. Regularity up to both boundary lines gives a smooth physical map, and continuity extends the equation to the whole closed strip. The longitudinal derivative is square integrable by comparison to the two actual outer strips. The structure bound at |T| + 2 then gives finite energy. For both signs the resulting native member has exactly the map read from the given tail, with both original full paths and both graph constraints.

This supplies the native solutions needed for the moving homotopy count. Continuity of the parametrization, the index calculation, evaluation of its weight and the global count still need separate arguments.

## Verification

[Checked source](https://github.com/gexahedron/unit-vector-flows-lean/commit/1c0180f7f82d135aaa2c46e3b086f707729b43b4) · [contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/1c0180f7f82d135aaa2c46e3b086f707729b43b4/ci/lean/contributions/moving-end-same-q-native-recovery-support-ea58.json) · [compiler receipts](checked.json) · [all declarations](audit.txt)

Fresh Mac run `1797176374288315000` checked 3 roots with warnings treated as errors. I verified the owned sources at this commit, direct dependencies, fresh outputs, controller and compiler hashes and 105386 inherited digests. The recursive axiom audit includes 139 declarations, 130 of them private. It found only `propext`, `Quot.sound` and `Classical.choice`. The inputs to this result were reviewed against the original geometric statement above.

The [separate Linux run, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49129095018/attempts/1) was pending at review. No failing owned root or checkpoint was available from that run. Only the local fresh check is asserted here. This supporting proof leaves `continuation-homotopies` open.
