# Independent source review: Production canonical norm aliases

**Accepted as an uncompiled source candidate.** The reviewed commit is `9e8370722271788f8b6fcf9faa491846ec8f10b2`, sole child of `3407bd78eb57402ce7494bef59ce6c4c443e9353`. The complete remote comparison contains one changed file, `MovingProduction.lean`, with Git blob `e2b3d49a2f36c632689d661e701c2edb4eba75b4` and SHA256 `40f0588cfd6340f30f9fc166834a5ff5d19e358edd36744e1285844270a85769`.

Removing exactly the new three-instance block and `diagnostics` option recovers the complete original file. The public theorem header, original premises, proof body and imports are byte-identical. The heartbeat limit remains 17,000,000 and synthesis limit remains 240,000.

## Canonical values and mathematical contract

The three local aliases supply the existing restricted `Submodule.normedSpace` value on the weighted state, followed by the existing `Prod.normedSpace` value on state×Parameter and state×ℝ. The first two constructions are already used by the native moving-section supplier. The third names the same product structure on the real-neck domain already present in this theorem. These aliases introduce no free geometric structure or assumption.

The public smoothness clause already explicitly supplies the same restricted and product values. Making those canonical instances available throughout the statement preserves the original weighted completion and both derivative domains.

The existential reference C, coefficient functions G/F and smoothness proofs are unchanged. The state operator remains the literal spatial linearization of that packet. The real-neck derivative remains the derivative of `q ↦ Ψ(q.1,(q.2,p₀.2))`, with the original Hilbert pair fixed. There is no reference reselection, added Fredholm premise or substitution of the actual translated Hamiltonian family.

The unchanged assembly is also faithful at its two interfaces: `Meta.stateOperator` unfolds directly to the public L by the RawSection definition, and `moving_geometricDerivative_isFredholm` uses the same L and the actual fixed-parameter section derivative.

## Diagnostics and audit coverage

Pinned Lean source registers `diagnostics` as a collection flag. Its reporting functions emit counters and proof statistics through `logInfo`; the source does not change either resource limit or suppress warnings. The exact source identities and relevant functions are recorded in the accompanying JSON.

MovingAudit remains Git blob `6292ca53b6194e1f56ade62f43c40d12f41fc99a`. It publicly imports and imports-all Production, requires the same public theorem, enumerates every declaration by actual module origin, and recursively checks axioms against propext/Classical.choice/Quot.sound. Thus all three new alias definitions are covered automatically. The 43-root/six-audit scope is unchanged; declaration totals remain dynamic.

## Acceptance boundary

The local process was externally killed before the import sentinel, so it provides no theorem/header result. This review makes no claim that the aliases fix the timeout or that the candidate compiles. The final elaborated type and all origin declarations remain subject to the existing hosted exact-source fresh gate and complete audit evidence.

No source edit, Lean process, test or workflow trigger was performed by this reviewer. The target action remains Open and compiler-pending.
