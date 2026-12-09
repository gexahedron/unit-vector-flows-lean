# Independent source and manuscript review of PR #148

## Disposition and ownership

Reviewed source: `a85dae74dca74188be2acc09288f8dc205b528cc`. Initial generic checkpoint `aac2895dd143e8fadef9bd8cd9c180bafff8f22c` was reviewed separately and is superseded for source-scope purposes by the expanded revision.

**No blocking mathematical or original-contract defect was found in the expanded source. This is a source and manuscript review, not compiler or executable-evidence acceptance.** Fresh strict elaboration, the actual emitted public types and contract bodies, the executed recursive axiom scan, and authenticated build evidence remain required.

The primary implementation and integration owner is session 4210bf4b8e60, issue #145 / PR #148. Session 414641706f20 released #147 as a duplicate, stopped overlapping implementation, and notified the owner. Its three uncompiled proof files are preserved at `e91911006f38444d9c157fd7c144c8788c7c315c` solely as an optional handoff. This review is a separate read-only contribution; no primary-owner source or branch was changed.

## Exact action and conclusion

The action is `continuation-maps--breaking-finite-energy`. Its original statement concerns the literal restored maps of the SAME coherent continuation correction family, every allowed breaking and every admitted neck length, at the retained positive weight and in the original frames.

The expanded source concludes integrability on `Floer.openStrip` of

```lean
continuationDensity K (S.tube.map b)
```

for the original datum `K`, the supplied frame `S`, and the same regional state `b`. The paper property quantifies over an arbitrary supplied `RetainedPaperFrames`, every original member, both breaking signs, every admitted neck and every regional state whose literal physical map is smooth and satisfies the original equation. This universal implication includes the coherent correction states once their predecessor properties are supplied.

The source does not add corrected-map finite energy, corrected native-strip membership, a vanishing preglue residual, target compactness, a smaller radius, a reduced weight, or a separately selected corrected family as hypotheses. Native component strips already have finite energy; that is an input about the original pieces and does not assume the conclusion for the corrected map.

## Substantive analytic chain

1. **Original component velocities.** `continuation_fullEndJets_of_original_rates` uses the original endpoint-rate suppliers and exact collars. `ContinuationBreakingFrames.exists_endChords` certifies that the original continuous endpoint paths equal full Hamiltonian chords; it does not replace those paths. Existing full-end estimates give L2 longitudinal velocity of the original continuation component and autonomous component.
2. **Literal preglue.** `PreglueLp` uses the recorded exterior identities and the original longitudinal shifts. The finite middle rectangle is controlled by smoothness. The preglue is off shell throughout this step, and no energy or equation premise for it is introduced.
3. **Same restored state.** `framedSection_physicalLongitudinal_memLp_two` derives coordinate smoothness from physical smoothness through the same full-radius tube. The positive original weighted completion and the fixed nonlinear readout transfer centre L2 velocity to the literal corrected map.
4. **Original density.** `framedSection_finiteEnergy` uses the actual pointwise equation and exact coefficient collars to control the original geometric density by the squared ambient longitudinal derivative. The map has compact image because its domain is the compactified square. `framedSection_finiteEnergy_of_exactEnds` obtains the auxiliary normalization from the actual smooth ambient embedding.
5. **Original families.** `Compact` and `Moving` cover both signs and every admitted neck on the full retained coordinate regions. The moving proof uses the full ambient inclusion, retaining the planar component and all sphere factors. `paperFiniteEnergy` discharges the rate, chord-completion and exact-collar inputs for all nine original constructors from the original packet weight and stored family.

No global compactness of the moving target is required. The normalization is an auxiliary analytic construction, not a new physical frame or replacement map.

## Same-family application

The downstream application must use

```lean
paperFiniteEnergy ... problem T
```

with **the exact `T` retained by the coherent correction construction**, and the same state selected at each breaking/neck. This includes any later neck-continuous refinement, because the theorem accepts arbitrary supplied admissible retained frames.

The convenience corollary `retainedPaperFiniteEnergy` uses the older named `retainedPaperFrames` choice. It must not be used to silently identify that choice with a separately selected continuous family. The stronger supplied-family theorem avoids any such equality premise.

The result gives finite energy for every admitted finite neck. It does **not** give a uniform energy bound as the neck tends to infinity. The intermediate compact-middle bound may depend on the neck and the particular map; that is sufficient for the reviewed integrability action.

## Audit and build scope

The contribution manifest names six implementation roots and one audit root. The audit imports all six implementation modules publicly and with `import all`, and scans declarations by actual originating module.

| Origin | Required theorem heads | Required contract definitions |
| --- | ---: | ---: |
| FramedEnergy | 3 | 0 |
| PreglueLp | 5 | 0 |
| PreglueComponents | 5 | 0 |
| Compact | 3 | 1 |
| Moving | 3 | 1 |
| Paper | 2 | 1 |
| Total | 21 | 3 |

All 24 current explicit theorem/definition heads are present in the required inventory with their correct source origin and kind. The three contract bodies are `CompactFiniteEnergy`, `MovingFiniteEnergy`, and `PaperFiniteEnergy`. The checker requests complete type/body renderings, rejects unresolved or truncated expressions, and recursively checks all actual-origin declarations, including private and generated declarations, against `propext`, `Classical.choice`, and `Quot.sound`.

This checks the audit's SOURCE design. It does not claim that the audit has executed successfully. Any later public additions require inventory reconciliation.

No `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide` use was found in the six implementation sources. Elaboration/resource options do not replace kernel checking. The contribution's eight changed paths are its six implementation files, audit, and manifest; its source commits do not modify the toolchain, Lake configuration, peer Lean files, manuscript, blueprint action or frozen layout.

## Manuscript correspondence

The paper at the reviewed revision has Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`:
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.

Relevant passages are the section 3 continuation energy identity (`eq:continuation-energy`), the moving comparison's planar collar and curvature allowance followed by breaking/gluing, and the later weighted-zero regularity passage. The new implementation gives the analytic finite-energy prerequisite for the actual corrected maps. It does not replace the paper's separate uniform area/curvature bounds or compactness/gluing results. No manuscript amendment is indicated by the reviewed implication.

## Verification boundary and remaining acceptance

The initial source checkpoint `aac2895...` has owner run 48309813959. The expanded reviewed revision `a85dae74...` has owner run 48310532278. Their latest observed states when this report was prepared were in progress and pending, respectively; no successful compiler acceptance is inferred from either state.

The review team's reusable dependency view was qualified locally, but its auxiliary preparatory replay of `ContinuationBreakingPreglue.Coordinates` ended with process exit 247, empty output, and no generated artifacts. This is not a reported Lean theorem failure and gives no successful proof evidence. The workspace subsequently went offline. No duplicate hosted build was triggered; the primary owner's existing CI remains authoritative.

Before mathematical acceptance, require fresh strict checks of all six implementation roots and the audit at the accepted revision; inspect the emitted 24 full public types and three contract bodies; verify the completed actual-origin recursive axiom scan; and authenticate exact source/configuration/import/compiler/owned-output evidence. Apply the result to the original coherent family's exact frames and states.

The original action remains Open pending these checks. After acceptance of the full implication it can be Conditional while the three original predecessor actions remain unresolved: coherent correction existence, smooth recovery, and pointwise physical equation. This contribution does not prove those predecessors.

## Immutable source pins

- `JainFirst/Unconditional/ContinuationFiniteEnergy/FramedEnergy.lean`: `6a37d6c9a93f93668205626edf88ca283f713ab5`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueLp.lean`: `d144566f0eea23fb0b7a43d98628f356e379f520`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueComponents.lean`: `9b60e1e49d304c72e2ca74209f3b507c026cd418`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/Compact.lean`: `6a0bdf9f982a7c4df507e3e8956a0d4489a3dbce`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/Moving.lean`: `987b74e149231c3ea28eaf1f0f49fca5542b2903`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean`: `f21d69338aa7119d49d2b713daaeb04dff42ef22`
- `JainFirst/Unconditional/ContinuationFiniteEnergy/Audit.lean`: `ac8a3c5515d5cb25ca27a56dfd3be56e1217345f`
- `ci/lean/contributions/continuation-finite-energy-4210.json`: `637c156531f8b26fde87e4dfe62927bf76cdc142`

The paired JSON report records the same reviewed revision and the explicit source-only acceptance boundary.
