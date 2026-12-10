# Compact source elaboration repairs for parameter Fredholmness

This records a narrow repair to eight of the fifteen compact dependency modules originally supplied by issue #170 at `13a8d42eaa2f68da16a8aba38afc44d61a694712`. The original source credit and all original Git blob identities are preserved in [compact-peer-source.json](compact-peer-source.json). Seven copied modules are unchanged.

## Authenticated diagnostic

The failed first build was run `48524570322`, attempt 1, actual checkout `f6cc5fb1a271f7f5d1be399346bfc76df1bcfd96`. The subsequent fixed-scope validation authenticated its complete checkpoint with the unchanged controller and published a small prior-progress packet. Both the large checkpoint and small packet identities are recorded in the source inventory.

The errors are Lean elaboration failures: referenced finite-dimensional section instances were explicitly omitted from proof declarations; the frozen-cap inequalities also left a Boolean conditional unreduced. The operator-coefficient file reported an instance-synthesis error in the same failed declaration context. Its elimination still requires the next compiler result.

## Changes and mathematical scope

- `CompactLimitReadout` retains the two finite-dimensional boundary-model instances already declared in the surrounding section. The germ equality and fibre-derivative conclusion are unchanged.
- `CompactOperatorCoefficients` retains the same instances throughout the coefficient declarations. The principal, potential, completed operator, bounds and operator-equality conclusions are unchanged.
- `CompactCertifiedEnds` retains those instances and explicitly presents the two reduced scalar inequality goals after splitting the original Boolean end. The actual cap remains `|T| + 2` and the evaluated endpoints remain `±(|T| + 3)`.

The same omission repair propagates to four direct consumers: `CompactNormalizedEnds`, `CompactCompletedFredholm`, `CompactSignedFrame`, and `CompactCoefficientTail`. They use the identical retained-reference types and the now-corrected coefficient lemmas. Their conclusions and all mathematical proof steps are unchanged. These four were blocked behind the originally failing modules, so the propagation is based on the explicit required-instance dependency, not a claim that their compiler diagnostics have already been observed. The distinct generic `CompactFrozenEndAttachment` omissions are left unchanged pending an actual diagnostic.

The boundaryless and manifold instances that are not required by these declaration proofs remain omitted. No data are reselected, no Hamiltonian is replaced, and no spectral, end-jet or Fredholm premise is added to a terminal theorem. The concrete original geometric boundary models already have the retained finite-dimensional instances.

This checkpoint is source repair only. It does not claim successful compilation, completed recursive axiom audits, or mathematical acceptance. The combined contribution must pass the unchanged explicit fresh gate and independent closed-type review.

## Second compiler diagnostic and exact strip-name repair

The supported ordinary seven-root diagnostic at proof `fd6d312d7574d9ef5c8532fa1b9627aed85caa37` ran as `48570049364`, attempt 1, checkout `936485fa69a6c9223998bdd228e2391e6214d707`. Its complete bounded current packet is artifact `16418242156` (9,687 bytes, SHA256 `6f87bce5f3d728df1be55caee836ee27000c9a5149534ddc88f158f8d0407f5c`). The full incremental log was independently recovered and its 26,938 bytes matched SHA256 `6dcfa9e17da8775441d6bc0b9c9e0c2dcef71fde5a629e3b06d628bc28c7219f`. This was a seven-module incremental diagnostic, with no action and no audit roots; it cannot establish full-action acceptance.

`CompactCertifiedEnds` built in that run. It is unchanged in this second repair. `CompactOperatorCoefficients` and `CompactLimitReadout` produced the remaining compact diagnostics: a strip-domain name collision, missing canonical module instances for the concrete first-jet alias, local notation parsed as an identifier before a field projection, and elaboration timeouts after those failures. The heartbeat limits are unchanged; the repair addresses the explicit typing and name-resolution problems before any further compiler diagnosis.

The definitions at the exact proof source are:

- `JainFirst.Pairwise.closedStrip`, in `ScalarMaximum.lean` (Git blob `c414991380e74fddf2d844fc91dae0b784c80598`): `Set.univ ×ˢ Set.Icc 0 1`.
- `JainFirst.Floer.closedStrip`, in `Floer/StripDomain.lean` (Git blob `62cb92abf9466078052440dff701bfe872ce5452`): `{z : ℝ × ℝ | z.2 ∈ Set.Icc 0 1}`.

These sets are extensionally equal: membership in the first is `z.1 ∈ Set.univ ∧ z.2 ∈ Set.Icc 0 1`, which is equivalent to membership in the second. They are not automatically definitionally equal, because the first representation carries the extra trivial conjunct. The retained physical reference explicitly supplies its smoothness and first-jet identity on `Floer.closedStrip`; its ambient curve and weighted measure use `Floer.openStrip`. The repaired statements and proof intermediates now name those exact original domains. No restriction, enlargement, endpoint change, new domain assumption or change of the intended operator is made. No explicit set-transport premise is needed after all these consumer annotations refer to the supplier's own domain.

The same collision is removed from the three direct compact consumers `CompactCompletedFredholm`, `CompactNormalizedEnds`, and `CompactCertifiedFredholm`. Their retained smoothness, boundary readbacks, frozen first jets and closed-strip density argument all concern that same Floer strip. The generic `FixedZero` source has a different enclosing namespace and already resolves its unqualified name to the Floer definition, so it remains unchanged.

The alias `CompactReadoutJet index` is exactly `CompactReadoutFeature index × ((ℝ × ℝ) →L[ℝ] CompactReadoutFeature index)`, as defined in the original `CompactReadout` supplier (Git blob `de1fea7715af8b45fe6160f69f54ab747bbf17f9`). The five repaired consumers bind its existing product and continuous-linear-map `NormedSpace`/`Module` instances explicitly, following the same canonical construction already used by the peer moving-reference supplier. These local instance definitions introduce no caller-supplied structure, no new norm or scalar operation, and no new analytic premise. They avoid repeatedly asking elaboration to infer the same deeply nested concrete structures. The two continuity facts in `CompactLimitReadout` also receive explicit names for their already-existing domains; their proofs and the limit/germ argument remain the same.

Finally, `incl` is a local notation in `CompactLimitReadout` and `CompactCompletedFredholm`. Writing `(incl).contMDiff` makes Lean elaborate the notation as the existing smooth embedding before using its field. The original producers `CompactReferenceRetain` and `CompactCertifiedReference` use a local `let incl`, so their valid field notation is unchanged.

This second source repair remains compiler-pending. All original parameters, finite-dimensional boundary-model instances, retained witnesses, spectral hypotheses and end-jet conclusions remain in force. The full explicit contribution must still pass its unchanged fresh gate, exhaustive recursive audits and independent contract/evidence review.

## Third compiler diagnostic: explicit topological limit composition

The full 42-root validation of proof `5b631bfd1b41d27576d5ade59a52defca1bcaf21` runs as `48578169098`, attempt 1, checkout `677a9aed8b042da1d80f723ba222b1a40999d3b9`, job `149264229927`. At approximately 15:41 UTC on 2026-12-10, the root reviewer inspected its authenticated live GitHub job page and observed a deterministic `isDefEq` timeout at line 173:17 of `CompactLimitReadout` (source blob `38ce47ea0c1c76b4969fb11900eac8499f0679bd`), followed by a declaration-level `whnf` timeout at line 90:0. Both reported the existing `maxHeartbeats 9000000` budget. The complete current diagnostic artifact was not yet available when this repair was checkpointed; this paragraph records the live observation and does not substitute for the later immutable compiler receipts.

The hot expression was the nested application `(hG _ ⟨hD, hx.1⟩).tendsto.comp (...)`. It asked Lean to infer the point, source neighborhood, map and several dependent packet coercions while checking a large concrete coefficient type. The matching `hH` composition had the same shape. The repair adds one private topological lemma, `compactLimit_eq_of_continuousOn`, before the retained-packet section variables. It proves the same elementary statement for abstract maps into a Hausdorff space: a convergent net eventually lies in both continuity domains, the maps agree eventually on the net, and therefore their values agree at its limit. Both within-neighborhood filters and both composed `Tendsto` statements are written explicitly. The retained-packet proof supplies exactly its existing continuity, convergence, membership and native-equality facts to that lemma. Its two local coefficient pairs also receive their existing explicit codomain `(Fibre →L[ℝ] Fibre) × Fibre`.

The public `limit_eq_physicalReadout` statement is byte-identical to the preceding checkpoint. Its retained construction, original parameter, actual cap `|p₀.1| + 2`, physical readout, Floer strip domains, nonlinear equality near zero and final derivative equality are unchanged. In particular, the proof still obtains equality of germs and then uses `EventuallyEq.fderiv_eq`; it never differentiates a merely pointwise limit. The generic helper introduces no caller-supplied hypothesis, and its Hausdorff target instance is the existing product topology of the finite-dimensional coefficient pair. No heartbeat limit, linter setting, axiom allowlist or controller is changed.

The existing `CompactAudit` imports this source with all declarations and enumerates its actual module origin, so the new private theorem is included automatically in the recursive axiom inventory. The 42-root contribution and its six audit roots are unchanged. Source checkpoint `7b3b81df05d4c39140cc301cf40890b4475ba8ad` remains compiler-pending; only a later successful exact fresh gate and independent evidence review can establish acceptance.
