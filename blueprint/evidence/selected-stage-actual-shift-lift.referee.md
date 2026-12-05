# Independent source review: retained actual selected-stage shift lift

Review date: 2026-12-05. Reviewer: `selected_inverse_referee`.

**Verdict: PASS — source mathematics and the complete active `mixed-regularity--actual-shift-lift` contract.** The source constructs one retained continuous local weighted lift through zero for the literal original shifts, in the same retained section, before any readout window is chosen. No mathematical or full-contract gap was found. Kernel verification and the exhaustive elaborated-environment audit remain separate evidence.

## Exact source identity and review boundary

The reviewed implementation is:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeSelectedStageActualShiftLift.lean` | `e99fc681e5d4abd59b4dee23dad198c72f158e6d7d08f7a98e12bc6ee9bfece4` |

The substantive supporting sources independently read were:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeSelectedStageActualWeightedInverse.lean` | `57e9540420e3d6a7de3b0e4acbbd53d8cf822d5a58f9556800e9dfa8b15e91fa` |
| `JainFirst/Floer/StripLongitudinalShift.lean` | `89a5ebc79ef00071406441e5e698867ef3ce713f662244ef751b3e81c738fe8a` |
| `JainFirst/Floer/CompactStripShift.lean` | `a4ca9e92d82b5711451dc89ed9cc7b1b4f1a3c56ee39c3af780bed569771dbe9` |
| `JainFirst/Floer/StripTopologyCore.lean` | `29699522fdd20dc2f81c18773378a64f105c20d1a413868cb999fe3e08fcd9c3` |

I read the root `AGENTS.md`, the exact current active node, its accepted same-section-inverse prerequisite, its direct derivative consumer, and the nine required API names/kinds in `selected_shift_lift/required-heads.json`. The latter file's explicitly labelled draft hash is not used as a final source binding; the final implementation hash above is checked directly.

I made no Lean-source, build, Git, canonical metadata or blueprint edits. Only this report and its verdict JSON are written by this review. A delegated read-only review of the canonical compact/native shift primitives independently reached the same conclusion. Producer summaries and compilation claims were not substituted for reading the proofs.

## Exact original action and scope

The active statement is: “The literal translation curve of each actual strip u of P has a continuous weighted lift fᵤ through zero in the same source of Cᵤ, representing the original shifted maps for all sufficiently small shifts.” Its witness bindings retain the original ordinary-stage family, selected positive weight, selected physical section, and the lift produced by this action. Its direct consumer, `mixed-regularity--selected-shift-derivative`, asks separately for the Banach derivative of this exact retained lift.

`exists_nativeSelectedStage_actualShiftLift` (lines 95–120) fixes arbitrary original `P`, its original `hw : StageWeight G φ P δ`, a nonempty stage `hs : s ≠ ∅`, complete ordered chords `i o : mixedStageChord G (P.data s) s`, and arbitrary actual `u : Strip (P.data s) i o`. It uses exactly

```lean
let C := selectedSection G φ P hw hs u
```

and constructs a function into precisely `StripW1p δ C.planes 4`. The conclusion is `f 0 = 0`, `ContinuousAt f 0`, and one positive radius with `ContinuousOn f (ball 0 r)`. For every `|b| < r`, the value lies in the original `C.chart.region`, maps literally to `compactStripShift b u.map`, and satisfies the original `C.chart.sectionMap = 0`.

The nonempty-stage domain is exactly that of its accepted inverse prerequisite and of `selectedSection`; the prerequisite's active statement and assumptions already state it explicitly. Nothing here adds a restriction to those available retained-section inputs, and nothing claims a base-stage section or inverse. The separate base-stage action remains separate.

No lift is accepted as an argument to the public existence theorem. The node's instruction to use exactly `fᵤ` is fulfilled by constructing and naming it here for later consumers, rather than read as a circular supplied-lift premise. No zero-Hamiltonian condition, nonstationarity, alternate datum/family, derivative, invertible linearization, reduced weight or separately chosen chart/frame/tube is assumed.

## Canonical native shifts preserve the original problem

The actual curve is `m b := compactStripShift b u.map`. `continuous_nativeShiftMaps` (lines 88–91) derives its continuity from the joint continuity of `compactStripShift`. This is continuity in the original `C(ChordInterval × ChordInterval, Pt)` topology. The native strip topology is induced by this same compactified map; no weighted topology is substituted as a hypothesis on the native curve.

The compact shift precomposes with the literal compactified interval shift. On finite strip coordinates it is exactly `(s,t) ↦ (s+b,t)`, and its zero value is the original compactified map. The compact interval shift fixes both longitudinal ends.

I inspected `Strip.longitudinalShift`, which produces `Strip A input output` for every real shift. The datum, both branes and complete chord paths are unchanged. Its smoothness follows from source translation on the closed strip. Because only the longitudinal source coordinate changes, the original time-dependent Hamiltonian and complex structure are evaluated at the same time. The chain rule gives the actual translated Hamiltonian equation. The original density is exactly translated, and translation preserves the measure restricted to `openStrip`, so the original known native strip's finite energy supplies that of its shift. Nonstationarity is used only in its separate preservation theorem, not in this constructor.

Consequently the source proves

```lean
Actual (m b) := ∃ v : Strip (P.data s) i o, v.map = m b
```

with the literal witness `u.longitudinalShift b` and its exact map theorem. It does not insert a different physical solution or ask the consumer to supply a shifted-strip witness.

## Construction from the same retained inverse

The existence proof applies `exists_nativeSelectedStage_actualWeightedInverse` exactly once to `G, φ, P, hw, hs, u`. Its continuous reader takes actual same-ended maps in an open native neighbourhood of `u.map` into the unchanged selected section. The reader's centre clause sends every input with map `u.map` to zero, and its specification gives region membership, literal map identity and section zero.

The private `lift_continuous_actual_curve` (lines 34–71) proves the elementary local construction. It forms the open real set `V := m ⁻¹' O`, which contains zero by continuity and `m 0 = u.map`. On `V`, it sends `a` to the actual-map subtype point and composes that continuous subtype map with the accepted reader. It defines a total function on `ℝ` by this reader on `V` and zero elsewhere. Its restriction to `V` is proved continuous; the inverse's centre clause proves `f 0 = 0`. An open ball about zero contained in `V` supplies a positive radius and the stated local specification.

The arbitrary zero extension outside `V` is used only to give the requested function domain `ℝ`. The proof never asserts its continuity, representation or zero equation outside the resulting local interval. Continuity at zero follows from continuity on the open neighbourhood, not from continuity of the piecewise extension at every boundary point.

The supplied `Spec` is precisely membership in `C.chart.region`, equality of `C.chart.map x` with the original shifted map, and `C.chart.sectionMap x = 0`. These facts are obtained from the same inverse reader. No weighted-shift estimate, differentiability of a shift action on completed states, extra derivative bound or separately supplied lift is used.

## One selected curve and radius before every readout

`selectedShiftLift` (lines 124–129) chooses the curve once from the proved existence theorem. Its arguments are only the fixed original data, `P`, `hw`, `hs`, and `u`. No local window, chord time, end, derivative or later consumer is an argument. `selectedShiftLift_spec` (lines 132–142) is the corresponding `Classical.choose_spec`, hence concerns that exact named curve and that exact `C`.

`selectedShiftRadius` (lines 145–150) then chooses a radius from the specification of the already selected curve. It does not choose another curve. `selectedShiftRadius_spec` (lines 152–163) concerns exactly those two definitions. All subsequent local conclusions use this one radius, rather than a new existential witness selected after a readout window.

The map conclusion is equality of continuous maps on the entire original compactified square for every shift in this interval. Therefore every later local-window restriction is a restriction of the same equality for the same `fᵤ` and radius; the construction does not reselect the lift window by window. The radius is chosen after the strip, as permitted by the local action, and before all such readouts.

`selectedShiftLift_eventually` (lines 167–179) turns this same retained radius into the exact eventual regional/map/section-zero family near zero. It provides continuity/representation inputs suitable for the separate derivative action without claiming that derivative.

`selectedShiftLift_endpoints` (lines 182–196) uses the same fixed map identity and the canonical actual shifted strip to prove, for every `t : ChordInterval`,

```lean
C.chart.map (f b) (chordStart,t) = o.val t
C.chart.map (f b) (chordFinish,t) = i.val t
```

Thus it retains both complete original parametrized chord paths, with the original output-at-negative-infinity/input-at-positive-infinity orientation. This is stronger than retaining only chord start points or the boundary intersection points.

`selectedShiftLift_proof_irrel` (lines 199–204) proves that changing only the proofs of the same `StageWeight` and nonempty-stage propositions does not reselect `fᵤ`. No independent section witness is extracted anywhere.

## APIs, limits and verification status

All nine requested public APIs are present with the required kinds: seven theorems and the two definitions `selectedShiftLift` and `selectedShiftRadius`. Their properties consistently name the same retained definitions. The local exponent and Pi-manifold instances are proved for the existing concrete spaces and add no new public hypothesis.

This establishes the entire active local continuous-lift action. It establishes neither a globally continuous weighted translation action nor a derivative of `fᵤ`, an identification with `selectedOrbit`, a smooth action on all completed zeros, quotient-slice coverage, a quotient construction, or collars. Those claims must not be inferred from this report or used to promote their separate nodes. In particular the active derivative consumer remains a separate mathematical obligation.

A textual scan of the final implementation found no `sorry`, `admit`, `sorryAx`, axiom declaration, unsafe proof bypass or `native_decide`. This scan is not an elaborated-environment axiom audit.

The coordinator supplied the exact-source strict PASS binding `e99fc681e5d4abd59b4dee23dad198c72f158e6d7d08f7a98e12bc6ee9bfece4`. This review ran no compiler, inspected no compiled theorem type, and supplied no kernel or recursive-axiom audit receipt. The one-owner exhaustive origin/public-API/Std3 audit is separate coordinator evidence. This source-mathematical PASS does not make a whole-project kernel claim.
