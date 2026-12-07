# Continuation endpoint caps: independent source, contract and manuscript review

**Review history:** the original fourteen-module review below is retained verbatim as the earlier review. The final addendum records the subsequent three-module sewn-cap implementation, expanded audit inventory and first hosted run. Its updated source-level scope supersedes the earlier description of the direct repair as unimplemented; strict acceptance of the expanded packet remains pending.

**Source-review verdict: accepted for the stated gauge-straightened cap constructions and their area results.** The selected comparison application and universal same-endpoint exact-tail family application retain the original data and prove the displayed geometric and area conclusions. They do not yet attach those caps to the literal sewn collar of PR71.

**Strict kernel acceptance: pending.** This report records a mathematical/interface review, not a successful Lean execution or an axiom-audit receipt. The final source hashes and compiled inventory must be recorded only after the actual exact-source checks and compile-driven corrections.

**Original broad blueprint actions: retain Open.** Both `cylindrical-continuation-energy--endpoint-caps` and `cylindrical-continuation-energy--endpoint-area-bound` require attachment to the same actual collared strips. A gauge pullback and the literal adjoining of a lower band are different maps on finite slices. Their relation must be formalized before the current result can close those original actions.

## Review scope and independence

The reviewer `/root/ordinary_frontier` independently read the fourteen endpoint-cap implementation sources, their selected-data interfaces, the relevant pre-existing chart-cap and native moving-strip APIs, and the manuscript passages identified below. The reviewer did not author any of those fourteen mathematical implementation modules. The reviewer authored only the exhaustive audit module and this referee report. Review of the audit by this reviewer is therefore an authorship check, not an independent authorship review.

The root agent supplied the complementary independent audit review: actual module provenance rather than namespace-prefix selection, all private/generated originating declarations, direct public/import-all imports, public owner/export/kind guards, and recursive axiom dependencies restricted to `propext`, `Classical.choice`, and `Quot.sound`. The pinned Lean `collectAxioms` implementation itself uses a nonexporting environment to access private bodies. Root also independently reviewed the cap and product-area mathematical sources. These source reviews are separate from kernel execution.

The mathematical scope is endpoint-cap construction and the area of those exact maps. No collared relative-class identity, Maslov comparison, global continuation energy bound, compactification, gluing theorem or count is certified here.

## Original contract and datum retention

The original cap action asks for the required caps of the same actual full-product continuation strip after its fixed-boundary collar. The area action asks for one uniform allowance for the same actual caps throughout the required family. The complete-source audit requires the identical datum, moving tracks, endpoint maps, class and parameter to survive into downstream consumers. It does not impose a point-collapse requirement on all transformed endpoint paths.

The selected wrappers retain literally

```lean
Datum = retainedData hQ W p s b
WB = NativeCylindricalAdmissible.bufferedWindow W
```

They retain the original full input/output maps and `OriginalPacketCylindricalWeight`. The packet weight is not shrunk or independently selected again. The original rate witnesses supply the simultaneous Darboux charts and their two boundary planes. The charts precede the auxiliary continuation parameter and every solution. The same `K.family` supplies exact endpoint Hamiltonian/complex-structure collars and exact lower-brane tails. The existing retained Hamiltonian-zero theorem discharges constancy of the original chord maps.

The native radial caps, cut sequences and original area limits are constructed for the same finite-energy `ContinuationStrip`. No cap-area convergence premise or new asymptotic rate is inserted. Middle boundary tracks may move: only the literal autonomous tails are needed. The manifold is the full complex-line/sphere product throughout.

## Manuscript correspondence

The manuscript source is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.

* Its mapping-cone discussion near lines 630–710 keeps boundary labels distinct and retains the parametrized open end chains. Equal-end comparisons and sewing depend on those full paths. Its explicit reparametrization argument there is longitudinal; it must not be cited as if it already formalized every transverse reparametrization needed below.
* `lem:vanishing-end-caps` near lines 904–945 proves radial cap area decay from uniform convergence to a constant chord, finite energy, and a centered simultaneous Darboux chart. The existing `ContinuationChartCaps` result supplies exactly this analytic mechanism on the original autonomous tails. The new code obtains its actual chart and boundary-plane hypotheses from the retained original endpoint witnesses.
* Section 3.1 near `eq:planar-collar-area` first adjoins a genuine boundary band, then separately uses the planar change of variables `Phi_{-(1-t) rho(s)}` for fixed-boundary analytic/index comparison. The limiting parametrized end paths are retained. The sewn surface and the gauge pullback are related constructions, but are not literally identical maps.

The current construction is faithful to the gauge change of variables and the original vanishing-cap lemma. The further comparison with the sewn surface is a formalization obligation. No manuscript correction is implied by this review.

## Gauge cap geometry and transverse flattening

The original zero-Hamiltonian chord is constant at a full-product point x. The gauge change of variables turns it into the generally nonconstant full path

```text
c_e(t) = Phi_{-(1-t)e}(x).
```

Its sphere coordinates are unchanged. Collapsing this path to a point would change the endpoint geometry. Mapping-cone classes permit the full path to remain as the open end.

The existing radial chart cap uses `theta = Real.smoothTransition`, so its outer edge is `u(a, theta(t))`. The new gauge cap uses the same flattening in its shear:

```text
G_C(r,t) = Phi_{-e(1-theta(t))}(C(r,t)).
```

The implementation proves full smoothness, the full flattened end path, the exact flattened cut of the gauge pullback, the fixed lower brane edge, and the unchanged upper edge. It never silently replaces theta by the identity. Its records retain raw and pushed maps together with their original charts and cuts. Class invariance under the relevant reparametrization is a separate downstream task.

## Full-product area proof and quantifiers

For `F' = sigma_1 - sigma_0`, the exact endpoint-shear formula has the sign

```text
area(G_C) = area(C)
  + e * integral_0^1 theta'(t)
      * [F(Re C(1,t)) - F(Re C(0,t))] dt.
```

The product-area proof evaluates the original `edgeForm` on native manifold derivatives. It splits the density into its planar and two sphere contributions. The two sphere-coordinate maps are literally identical before and after the gauge shear, so their contributions cancel. The integrated identity is for the complete original product form.

The original compactification gives uniform convergence of any continuous scalar observable to its constant endpoint value. Apply this to F composed with the real planar projection. The radial-edge primitive difference then tends uniformly to zero. The transition has total variation at most one, so the exact shear correction tends to zero. Combined with the constructed original cap-area limit, this proves that the same full-product pushed cap areas tend to zero.

The sum of their absolute areas tends to zero along the retained pair of cut sequences. Any prescribed positive allowance precedes all family, neck and solution parameters. A sufficiently late index may depend on the solution and the neck; no common cut location or uniform decay rate is asserted. For example, fixing the allowance to 1 or 2 gives the requested kind of family-independent bound for these constructed gauge caps.

No new confinement, derivative-bound or rate hypothesis is needed. The separate compact-window primitive estimate remains valid reusable support, but is not used by the stronger vanishing-area application.

## Same-endpoint families and round trips

A one-way comparison has end clocks `(0,1)` or `(1,0)`. A round trip has equal end clocks `(0,0)` or `(1,1)`. The family application handles that difference explicitly instead of reusing the comparison-specific `FullProductEndpointCaps` record.

`endpointClockPullback W clock (stripMap u.map)` uses the supplied physical clock. `SameEndFullProductEndpointCaps` uses the original starting clock at both ends. Exact clock-tail equations prove attachment to that clock's finite-cut pullback. Both full original endpoint paths remain in the record.

The chart-family predicates fix charts before arbitrary index types, family data, tracks, clocks, thresholds and solutions. Tail thresholds may depend on an arbitrarily large neck parameter. The selected round-trip theorem obtains the charts from the original packet. The area version adds every positive allowance before the family and its solutions, with no area-bound premise.

These are local endpoint-cap assertions. They do not require or prove a global relation between an arbitrary supplied clock and the entire middle moving boundary. An application to the exact retained relative family must still discharge its literal data/track/clock readbacks. That source attachment is distinct from the sewn-collar issue below.

## PR71: the actual sewn collar is a different map

The reviewer independently fetched the core, native, sewing and relative sources of [draft PR71](https://github.com/gexahedron/unit-vector-flows-lean/pull/71) at commit `b807c21675916ece7eb8d6f2e03dbcd56510074a`. The PR was draft and unaccepted at review time. It pins the separate relative-family dependency to PR67 commit `32eb0c811b2ddaf3abd924318d4231ed5cc285e0`. These sources were inspected read only and were not imported as accepted dependencies of this standalone contribution.

The decisive PR71 declarations are `nativeCollar_atInput`, `nativeCollar_atOutput`, `collaredSquare_original`, `collaredSquare_collar`, `exists_selectedCollaredSquare`, and `exists_relativeCollaredSquare`. `nativeCollar_atInput/Output` describe the added band paths. `collaredSquare` places the added band in the lower half and the entire unchanged original strip in the upper half. It is continuous, with smooth physical pieces; PR71 expressly does not assert seam smoothness.

For a constant original endpoint x on the moving lower graph with clock e, the sewn end traverses the added segment in the lower half and then stays at x in the upper half. It equals `c_e(min(2t,1))`. The gauge end is `c_e(t)`. Even for such constant original endpoints they are parametrized differently.

At a finite cut a the difference is larger. The sewn lower half uses the complete boundary point `u(a,0)` throughout that half; the upper half uses `u(a,2t-1)`. The gauge slice shears `u(a,t)` at every t. Thus the cut maps generally differ in both their planar coordinates and their sphere-coordinate parametrization. Equality or reparametrization of asymptotic end paths alone does not attach a gauge cap to the sewn finite-cut slice.

Accordingly, the current result does **not** close the literal sewn-collar endpoint action even for the selected comparison. It proves a complete selected gauge-cap construction. A direct sewn-cap construction or a proved cap/surface comparison with the sewn collar remains necessary. The same issue must also be handled for the retained relative family; merely proving equality of its physical clock to the generic clock is insufficient.

## Direct repair for the sewn collar

There is a direct local repair using the already constructed original raw cap, without an extra analytic estimate. Let C be the actual chart cap and e its constant tail clock. Its transverse flattening gives `C(r,t)=C(r,0)` for all `t <= 0`. Define the smooth full-product map

```text
S_C(r,t) = Phi_{-e(1-theta(2t))}(C(r,2t-1)),
R(t)     = (theta(2t) + theta(2t-1)) / 2.
```

This is a single smooth formula: compose the smooth cap with the affine transverse map and then the smooth planar gauge motion. No piecewise-smooth seam theorem is needed for S_C itself.

For `0 <= t <= 1/2`, the raw cap is at its bottom side, so S_C is exactly the constant-clock collar of `C(r,0)` at collar parameter `theta(2t)`. For `1/2 <= t <= 1`, the shear vanishes and S_C is `C(r,2t-1)`. The two descriptions match smoothly because the transition and the raw cap are flat at the seam.

The outer radial edge is exactly PR71's sewn cut composed with R. The inner radial edge is its sewn endpoint composed with the same R. The lower edge is on the fixed outgoing brane, and the upper edge is the original upper cap edge. R fixes 0, 1 and the seam 1/2, and flattens each half. The required proof must state this explicit reparametrization; neither the original raw theta nor R is the identity.

The signed area is

```text
area(S_C) = area(C)
  + e * [F(Re C(1,0)) - F(Re C(0,0))].
```

One route is to add the constant-clock collar area to the raw cap area. Another route uses the existing general-clock planar correction with `theta_new(t)=theta(2t)` and the map `C(r,2t-1)`, then changes variables. On the lower half C is transverse-constant, and on the upper half the clock derivative vanishes. All sphere contributions of the added band vanish in its collar direction. The primitive difference tends to zero by the already proved scalar readback at the original lower endpoint. Hence this repaired sewn-cap area also tends to zero.

This is a repair design, **not an implemented theorem in the present packet**. Exact readback to PR71's `collaredSquare`, its selected/relative adapters, and the common reparametrized window must be proved when those sources are accepted. Relative-class and Maslov consequences remain with their separate actions. No unpublished dependency is imported merely to claim closure.

## Recommended action wording and status

Keep both original statements unchanged and retain `open` unless the actual sewn-collar attachment is implemented and accepted. Suggested evidence wording follows.

For `cylindrical-continuation-energy--endpoint-caps`:

> Smooth full-product radial caps are constructed from the unchanged original packet, end charts and native continuation strips. Their gauge-sheared versions retain the full transformed end paths and exact flattened gauge-cut slices, in both selected comparison directions. Universal same-endpoint families admit the same construction with charts fixed before arbitrary family/neck parameters and exact-tail thresholds. Remaining in the original full scope: attach caps to the literal sewn collar, including its finite-cut map and explicit transverse reparametrization, and execute the retained relative-family source/clock/collar application. Gauge and sewn collar maps are not identified by assumption.

For `cylindrical-continuation-energy--endpoint-area-bound`:

> The same constructed full-product gauge-cap areas tend to zero, using the exact primitive correction, cancellation of unchanged sphere contributions and scalar readback from the original compactification. Any prescribed positive allowance precedes the family, neck and solution parameters; a solution-dependent later index attains it. The selected comparison and universal same-endpoint exact-tail family applications are supplied without extra cap-area, common-cut, decay-rate or confinement premises. Remaining for the original action: establish the area/attachment statement for the same literal sewn-collar caps and execute its retained relative-family application.

The confinement window is not a mathematical prerequisite of the new gauge-cap vanishing/allowance proof. It remains relevant elsewhere in continuation theory. The fixed-boundary collar, collared class, Maslov comparison, global energy and compactification actions retain their own scopes.

## Exhaustive audit and final source pins

The audit requires fourteen implementation origins and sixty-five explicit public heads: forty-six theorems, fifteen definitions and four inductive/structure heads. It enumerates every actual-origin constant, including private helpers and generated projections/recursors, and rejects any recursive axiom outside the exact three allowed names. Each required head must have its literal owner, public export status and declaration kind. Elaborated public types and deterministic type fingerprints are emitted for exact-source review.

The following manifest is the reviewed source-level inventory. Actual compiled declaration/private counts and strict acceptance facts remain pending. The final fifteen source SHA256 values (fourteen implementations plus Audit) will be entered after compile fixes and exact-source verification; provisional hashes must not be mistaken for accepted pins.

### Implementation origins and required heads

| Source suffix | Required public heads | Theorems | Definitions | Inductives |
| --- | ---: | ---: | ---: | ---: |
| `AreaPlanar` | 2 | 1 | 1 | 0 |
| `AreaCorrection` | 3 | 3 | 0 | 0 |
| `AreaBound` | 5 | 4 | 1 | 0 |
| `Caps` | 5 | 3 | 1 | 1 |
| `CapsShear` | 11 | 9 | 2 | 0 |
| `CapsSelected` | 3 | 2 | 1 | 0 |
| `AreaProduct` | 6 | 5 | 1 | 0 |
| `AreaVanishing` | 2 | 2 | 0 | 0 |
| `CapsApplication` | 4 | 2 | 0 | 2 |
| `CapsFamily` | 3 | 2 | 1 | 0 |
| `CapsFamilyApplication` | 7 | 4 | 2 | 1 |
| `AreaApplication` | 6 | 4 | 2 | 0 |
| `AreaFamily` | 6 | 3 | 3 | 0 |
| `AreaSelected` | 2 | 2 | 0 | 0 |
| **Total** | **65** | **46** | **15** | **4** |

#### NativeContinuationEndpointAreaPlanar

```text
JainFirst.Floer.PlanarGraphContinuation.endpointCapShear [definition]
JainFirst.Floer.PlanarGraphContinuation.areaDensity_endpointCapShear [theorem]
```

#### NativeContinuationEndpointAreaCorrection

```text
JainFirst.Floer.PlanarGraphContinuation.continuous_areaDensity [theorem]
JainFirst.Floer.PlanarGraphContinuation.integral_cap_square_eq_iterated [theorem]
JainFirst.Floer.PlanarGraphContinuation.integral_areaDensity_endpointCapShear [theorem]
```

#### NativeContinuationEndpointAreaBound

```text
JainFirst.Floer.PlanarGraphContinuation.endpointCapAreaCorrection [definition]
JainFirst.Floer.PlanarGraphContinuation.abs_endpointCapAreaCorrection_le [theorem]
JainFirst.Floer.PlanarGraphContinuation.abs_endpointCapAreaCorrection_le_two_mul [theorem]
JainFirst.Floer.PlanarGraphContinuation.exists_uniform_endpointCapAreaCorrection_bound [theorem]
JainFirst.Floer.PlanarGraphContinuation.tendsto_endpointCapAreaCorrection_zero [theorem]
```

#### NativeContinuationEndpointCaps

```text
JainFirst.Floer.RadialEndpointCapAt [inductive]
JainFirst.Floer.radialEndpointCapAt_stripChartCap [theorem]
JainFirst.Floer.ContinuationStrip.EndpointCapsAtCharts [definition]
JainFirst.Floer.ContinuationStrip.exists_radialEndpointCaps [theorem]
JainFirst.Floer.ContinuationStrip.endpointCapsAtCharts_of_witnesses [theorem]
```

#### NativeContinuationEndpointCapsShear

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedPath [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_endpointShearedPath [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_endpointShearedCap [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_zero [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_upper [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_lower [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_upper_mem [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one_eq_pullback [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedPath_eq_pullback_end [theorem]
```

#### NativeContinuationEndpointCapsSelected

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.EndpointCapCharts [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapCharts_of_actualRates [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapCharts_of_originalPacketWeight [theorem]
```

#### NativeContinuationEndpointAreaProduct

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointCapPlane [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_endpointCapPlane [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.differentiable_endpointCapPlane [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointCapPlane_endpointShearedCap [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.planeAreaDensity_endpointShearedCap [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_endpointShearedCap [theorem]
```

#### NativeContinuationEndpointAreaVanishing

```text
JainFirst.Floer.eventually_scalar_readback_atInput [theorem]
JainFirst.Floer.eventually_scalar_readback_atOutput [theorem]
```

#### NativeContinuationEndpointCapsApplication

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.EndpointCapAtPaths [inductive]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps [inductive]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.fullProductEndpointCaps_of_radial [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_fullEndpointCaps_of_originalPacketWeight [theorem]
```

#### NativeContinuationEndpointCapsFamily

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndpointCapCharts [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndpointCapCharts_of_actualRates [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_endpointCapCharts_of_originalPacketWeight [theorem]
```

#### NativeContinuationEndpointCapsFamilyApplication

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointClockPullback [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one_eq_clockPullback [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps [inductive]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndFullProductEndpointCaps_of_radial [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductCapCharts [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndFullProductCapCharts_of_radialCharts [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight [theorem]
```

#### NativeContinuationEndpointAreaApplication

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointShearedCap_atInput [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointShearedCap_atOutput [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.negativeArea [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.positiveArea [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.sheared_area_tendsto [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.exists_small_area_cuts [theorem]
```

#### NativeContinuationEndpointAreaFamily

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.negativeArea [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.positiveArea [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.sheared_area_tendsto [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.exists_small_area_cuts [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.SmallSameEndFullProductCapCharts [definition]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.smallSameEndFullProductCapCharts_of_caps [theorem]
```

#### NativeContinuationEndpointAreaSelected

```text
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_smallEndpointCaps_of_originalPacketWeight [theorem]
JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_smallEndpointCapCharts_of_originalPacketWeight [theorem]
```

### Final source hashes

Pending exact final-source compilation and reconciliation. The final table must contain all fourteen implementation files listed above and `NativeContinuationEndpointCapsAudit.lean`; no source hash is yet represented as a successful compiler acceptance pin.

## Addendum: sewn-cap implementation and first hosted execution

The direct repair described above now has source implementations in `NativeContinuationEndpointSewnCaps.lean`, `NativeContinuationEndpointSewnArea.lean` and `NativeContinuationEndpointSewnSelected.lean`. They were independently read in full. This addendum accepts their stated mathematical/interface scope at source-review level, **pending kernel execution**. It does not import or accept the unpublished PR71/relative-family dependencies and does not close either original broad action.

The geometric file implements the displayed single smooth formula and explicit parameter `endpointSewnParameter`. Both centre and attaching readbacks use that same parameter. The lower branch is identified with the actual graph band including every compact factor, and literal original chart caps supply their lower transverse plateau. The selected adapter retains the original cap record, datum, weight, charts, cuts and full end maps. Its attaching paths display the actual finite-cut clock `movingBoundaryClock forward (stripParameter (caps.negativeCut k))` and its positive analogue; the equalities to the endpoint clocks are discharged from the existing cut inequalities.

The native area proof splits the transverse integral into its two open halves. The lower half is an affine reparametrization of the existing sheared cap of the raw lower edge; the upper half is an affine reparametrization of the original cap. Public native density and interval substitution theorems establish the exact area identity. The seam is a null set; no smoothness assertion for the unsmoothed piecewise collar is introduced. The transverse-constant lower-edge map has zero full-form density, and the frozen shear theorem plus the fundamental theorem of calculus gives exactly

\[
\operatorname{Area}(S_C)=\operatorname{Area}(C)
 +e\bigl(F(\Re C(1,0))-F(\Re C(0,0))\bigr).
\]

The original compactification and the retained radial edge identities make the correction tend to zero. The selected theorem proves vanishing summed absolute sewn-cap areas and an arbitrary positive allowance placed before the solution parameters; no new convergence premise, cap chart, rate witness, derivative bound or solution-independent cut threshold is assumed. The explicit `I` annotations on the radial-cap hypotheses and the density/integrability type annotations only fix elaboration to the intended model and maps.

The integration obligation remains exact readback to PR71's `collaredSquare` with the same transverse reparametrization on the finite sewn window, followed by its required smooth/piecewise-smooth chain and relative-class comparison. The actual relative-homotopy producer and sewn same-endpoint family adapter also remain outside this selected-comparison wrapper. These are formalization obligations; no manuscript correction is justified.

The exhaustive audit now covers **seventeen implementation origins and ninety-seven literal public heads: seventy-one theorems, twenty-one definitions and five inductive heads**. All eighteen sources, including Audit, are fresh strict roots of the next validation. The new origins contribute respectively twenty heads (sixteen theorems, three definitions, one inductive), five theorems, and seven heads (four theorems, three definitions). Every explicit source declaration was reconciled with the audit manifest without missing, extra or incorrectly classified entries. Actual-origin enumeration of private/generated declarations, public type/export/kind checks and the exact recursive axiom allowance are unchanged. Final acceptance must record all eighteen source hashes and observed compiled counts.

The first hosted run, [47796981470](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47796981470), checked the earlier fifteen-source pin `86537a1a0f26486206e6f927d30fdcc4fe6d694d` using helper `23136dcc9fc8bd475e1d49899639f6d0375ead41`. GitHub reported completed failure. The reviewer independently queried the provider, authenticated evidence artifact `16050566027` (24,261,997 bytes; SHA256 `f40d1629c1ef12a6f581987cc64c05eb06039156d5a3676d3efb529aa9e9b312`), and recomputed every one of its 7,563 manifest-file hashes with no mismatch. The exact twenty-seven source/configuration/dependency hashes and all six actual target artifacts, logs, stable input snapshots and fresh strict receipts were verified for **AreaPlanar, AreaCorrection and CapsShear**. This is limited per-module execution evidence; the exhaustive audit and aggregate packet were not accepted. The archive correctly has `candidate_complete=false` and no acceptance-candidate file.

Two concrete blockers were reported: unused `Boundaryless` section-instance inclusion in Caps and unresolved implicit smoothness/clock parameters in AreaBound. The fixes add the exact instance omissions and explicit parameters; the identical smoothness inference pattern in AreaProduct was also made explicit. They preserve the intended mathematics. The expanded source packet, including the three sewn modules and updated Audit, awaits the next immutable hosted run. No local compiler was run by this reviewer.
