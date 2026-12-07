# PR 29 independent original-contract and cap review

Verdict: **PASS for all three stated mathematical actions at the reviewed sources. No mathematical blocker found.** This is a source/contract review, not a new compiler run or publication decision.

Source commit: `b0a2203d84536b0c0c52fdd2e90c59771f721109`. PR head: `e781e6667f412a7474743dbaa3c296ea4f3e39ef`. All six owned files and all inspected immutable dependencies are byte-identical between those commits; SHA-256 bindings are in `source-map.json`.

## Exact action coverage

- `strip-gluing--trine-coherent-class-addition`: `NativeTrineCoherentClass.lean:51–64` applies the actual full-region relative-homotopy theorem to the exact `C.regionalZero` and its literal native recovery. The recovery equality is `rfl`; no old correction inverse bound, replacement zero, class premise, or smaller tube region is used. Lines 68–78 take a maximum over the complete `TrineHeightBrokenConfigurations D` carrier. Lines 87–100 discharge its finiteness from the same original packet.
- `gluing-convergence--trine-coherent-total-energy`: `NativeTrineCoherentEnergy.lean:50–58` and `:62–72` apply the signed class identity to the same recovery and reuse the exact common class neck. The underlying `TrineRegionalZeroData.energy_eq_add_of_class` (`NativeTrineRegionalFamilyEnergy.lean:49–64`) uses original first-height Hamiltonian area/energy identities and cancellation of the full middle-chord term. The result is exact original quotient energy addition, not a convergence substitute. The selected wrapper at 82–94 uses `F.height a` and original packet finiteness.
- `local-index-gluing--trine-coherent-recovered-index-two`: `NativeTrineCoherentIndex.lean:45–53` explicitly retains both `hPacket` and `hCap` in all three subsequent declarations. Its pointwise application at 58–66 retains the same `C.nativeStrip`; the common-neck application at 82–91 uses the class threshold for the full original carrier. `TrineNativeFullIndexTwo` (`NativeTrineCoherentIndexCap.lean:76–87`) asserts an actual `StripSectionChart` with the original branes, literal full map equality, all full chord endpoints, section zero, and actual Fredholm/onto derivative of index and kernel dimension two. These analytic conclusions are constructed from the existing native-index theorem, not supplied as new hypotheses.

## Same selections and original cap

`Regional.lean:60–68` copies the original tube packet and offset, `C.correction`, its region proof and the exact offset equation. `NativeTrineCoherentRecovery.lean:114–127` defines the named recovery from that regional zero and proves literal whole-map equality. Thus these three actions use one coherent C, one original A/branch geometry, original source gauge and unchanged delta/rate. Threshold proofs do not reselect C or its maps.

The cap `coherentNativeIndexCap` depends only on epsilon and is named before the datum/weight (`IndexCap.lean:48–55`). The fixed-datum index application requires its inequality explicitly (`:125–143`); it never derives that inequality from an arbitrary `OriginalLocalPacket`. Nonstationarity is derived from exact original energy addition and a nonstationary original component (`:100–120`), rather than assumed for the recovery.

`NativeTrineCoherentSelectedInvariants.lean:75–103` calls the original physical-slice/coherent selector exactly once, with initial bound `min beta coherentNativeIndexCap`. The unchanged output retains delta below both caps, the separate original middle cap and its inequality, F/a, the whole original packet, A, the same physical slices, sliced inverse and C. Lines 46–70 attach all three invariants at one common neck of that same C. There is no second datum selection after F/a/delta, no later weight change, and no reuse of an old pointwise family's native-recovery field. The auxiliary selector at `IndexCap.lean:59–71` is not independently called by this selected-family proof.

## Consumers and scope

The current graph uses class addition for energy, index and trine local fullness; energy for broken collars and parameter/FullConverges equivalence; index for broken collars. These are prerequisites of the chosen proof, not obsolete alternatives.

The current `localFullness_of_originalPacket_pairClass` (`NativeCoherentGluingLocalFullnessTrine.lean:256–289`) uses the same class sum and the cap expression definitionally identical to `coherentNativeIndexCap`, constructing the needed spatial transport/tails/index witness at that exact recovery. It correctly does not infer a spatial quotient chart from an arbitrary existential full-section witness. `NativeTrineCoherentCollarSelected.lean:50–59` retains literal equality of collar native strips with `C.nativeStrip`; its same-packet consumer at 65–88 applies the coherent class theorem directly.

This review accepts the three action applications with their stated coherent-family and retained-cap ancestors. It does not independently accept the construction of C, phase inverse, recovery, local fullness, collars, coefficients or the final theorem.

## Audit inspection and validation boundary

The audit directly public/import-all imports all five implementation owners, checks exact actual originating module and public declaration kind for 18 required heads (16 theorems, 2 definitions), and recursively scans every actual-origin declaration including private/generated declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The archived audit summary reports 39 declarations, including 4 private declarations.

For all six owned files I independently compared the immutable source SHA-256 to both before/after source bindings in `/private/tmp/draft-audit-pr29-evidence.zip`; each matched and each receipt reports exit code 0. No Lean process, dependency build, cache mutation or Git write was performed. Root's independent artifact and publication review remains separate.
