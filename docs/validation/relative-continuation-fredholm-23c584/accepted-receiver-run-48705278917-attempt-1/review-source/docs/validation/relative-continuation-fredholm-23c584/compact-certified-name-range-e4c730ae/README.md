# Compact certified Fredholm name and carrier repair

Source checkpoint `e4c730ae26120681a763f0f85f2b01f25ea72e7a` is a sole child of proof 76346 and changes exactly one Lean file. Its three substitutions address the actual cb183 compiler messages: two unresolved `AdmissibleWeight` names and the range-submodule/Set mismatch.

Both premises now name the existing public `JainFirst.NativeInterface.AdmissibleWeight`, whose definition is exactly `0 < δ ∧ δ < gap`. The original positive weight and both original spectral gaps remain. The closed-range conclusion now explicitly applies `SetLike.coe` to the same `P.linearization.range` in the already fixed target `StripLp (E := Fibre) 4`.

Reversing these three substitutions recovers the entire previous file. The complete proof body, original C/P witnesses, cap, full chord paths, Hamiltonian, boundary planes, weight, state/target, imports, options and budgets are unchanged. No declaration, premise, instance or axiom is added. The existing exhaustive CompactAudit covers this origin and its scope remains unchanged.

The module was already one of the eight repaired peer dependencies, so the fifteen-file provenance split remains seven byte-identical and eight repaired. The original peer blob is retained; integration must update this row's current blob/hash.

The source repair is not compiler acceptance. The actual producer failed before fresh checks, and this checkpoint has not run Lean or triggered another producer. Root performs the independent integration review and the unchanged fresh gate remains required.
