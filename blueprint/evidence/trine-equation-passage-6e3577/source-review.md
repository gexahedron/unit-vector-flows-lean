# Independent source review: local-S equation passage

Reviewer: agent `/root/selection_review`, independent of the equation-passage implementation author and the root-written expanded consumer.

Disposition: **source-level mathematical and original-contract PASS; Lean compilation and execution evidence remain pending.**

Action: `ordinary-low-dimensional-compactification--trine-equation-passage`.
Original contract read from `blueprint/milestones.json` on baseline `e4cfc4eccfd9864045137615463a9e8683d8e4fe`.

## Findings

1. `smallEnergyGradient` applies `exists_uniform_smallEnergy_strip_independentEnds` to the constant `OnePoint Nat` family of the supplied datum. Its first derivative conclusion is exactly the real-product-source predicate `EquationPassage.SmallEnergyGradient`; there is no unproved identification of complex Euclidean balls and real product-norm balls. Taking a point from the eventual constant-family estimate does not change the supplied datum.
2. The six local boundary instances are the published manifold, boundaryless and compactness results for the actual `trineArcBrane false/true`. Their range equalities give the original `globalTrine/globalEquators`, and their published Lagrangian embeddings, the physical inclusion's isometry/immersion and the target symplectic theorem satisfy the geometric upgrade's hypotheses.
3. `equationPassageAt` selects the local energy threshold before the chord pair, sequence, finite exceptional set and limit. Its threshold is exactly one half of the mean-value threshold, as required by `equationPassageAt_of_smallEnergy`.
4. `retained_principalEquationPassage` is specialized to the literal supplied `F.data aL`, with arbitrary original full chords, arbitrary translations and the exact `WindowEnergySmall` premise. It uses only the first branch of `EquationPassageAt`, proving the original equation, boundary conditions, smoothness and all chart derivative convergence on the same supplied sequence and same limit. It does not choose a new subsequence, local datum, packet or exponential weight.
5. The root-written `Check.original_action_expanded` reproduces the six conjuncts of `PrincipalLimit` with the original product-of-three-spheres model. Its supplied maps and target-chart derivatives use the identical translated source. The direct exact application is definitionally the intended original-contract check; compiler elaboration is still pending.
6. `Audit.lean` directly imports both implementation modules publicly and with `import all`; it checks all four explicit public theorems for actual origin/export/kind and enumerates every actual-origin declaration, including private helpers, local instances and generated names. Recursive axioms outside `propext`, `Classical.choice`, `Quot.sound` cause failure. Audit execution is still required.
7. Paper section 3 uses bounded-energy compactness and the original Floer equation with the two specified boundary branes. This equation-passage construction is consistent with that use. It neither asserts removal at exceptional points nor finite energy/ends of the limit; those remain separate obligations. No manuscript amendment is required for this scoped result.

## Reviewed bytes

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/NativeTrineEquationPassage/Main.lean` | `309e84e070261cbd2d2c4644126681f70bae4c8633f3464e001295d5a3a2c0fb` |
| `JainFirst/Unconditional/NativeTrineEquationPassage/Consumer.lean` | `e3bf5a9f759eb2b2f4aa950ac21d7d7476c943a0c670969d409a86e934f460b0` |
| `JainFirst/Unconditional/NativeTrineEquationPassage/Audit.lean` | `8670a52ca833265ad9be17403d1a5d69f48c3e1835e62032d361ddc903a596e7` |
| `JainFirst/Unconditional/NativeTrineEquationPassage/Check.lean` | `4e26588331cf2a67ce60726637a28bdd1a1435bb7958481e10d21cacec07afaa` |
| `JainFirst/Unconditional/NativeTrineEquationPassage/CONTRACT.md` | `625b0a9f1b1387803ae7b608e7159a93291168f12ffdf290a922c4752d7205ef` |
