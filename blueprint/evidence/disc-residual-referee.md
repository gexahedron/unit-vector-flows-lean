# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: face-pregluing--disc-residual

Source: `research/agents/weight_actions/discresidual/referee/REPORT.md`

## Referee report: the minimal-disc preglue residual

**Action:** `face-pregluing--disc-residual`.
**Date:** 7 December 2026. **Referee:** `discref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it, with the section rules turned into headings by the
> coordinator and nothing else changed. Its notes and its compiled check are in the lane folder
> `research/agents/disc_residual/referee/` (not tracked); the check file is copied next to this report in the
> lane's working folder. The corrections it required are applied in the published record; see the list at the end.

VERDICT: Formalized is justified after the M changes (M1 to M3, record text only). The status is "proved", with no conditionalOn. There are no H findings.

The recorded statement is fully proved; it is not a narrower implication. The bounded map is the published preglue. The residual is the native stripResidual of the same datum. The constant comes before the node, the scale and the weight. The required carriers have no extra hypothesis, except the scale bounds 0 < εL < π of the trine datum S. Those bounds are carried by every ordinary family over the same F, and the other Formalized S actions also take them as parameters.

Context checked: origin/main is ahead of local HEAD (73e9690f). None of the commits in between touches NativeDiscFacePreglue*, Strips.lean, StripSpaces.lean, StripCore.lean or GeneratorsFlow.lean, so I compared git diff HEAD origin/main. On origin/main, face-pregluing is "proved", the only consumer is face-pregluing--disc-corrections, and the claim is present in coordination.md line 7.

### A. OBJECTS

The map is literally the published preglue.

- Every theorem is stated for compactifiedMap hω d node hε (NativeDiscFacePreglueCompactification.lean:147). This is the single choose of exists_compactifiedMap.
- Its residual is computed from compactifiedMap_stripMap, which says it equals physicalMap on closedStrip. The closed strip is a neighbourhood of every open-strip point (Pointwise.lean:171-180), so nothing is re-chosen.
- The adapters reduce to it by definition:
  - fibrePreglue = compactifiedMap hω (fibreDisc a) (Fibre.lean:112-115);
  - stationaryBubblePreglue (Faces.lean published, 221 lines);
  - ordinaryPreglue = fibrePreglue (Ordinary.lean:84-88);
  - trineFibrePreglue = fibrePreglue (TrineFibre);
  - trinePreglue = compactifiedMap … (trineAttachedDisc C) C.profile.point.re (Trine.lean:105-107).
- The lane's Faces.lean typechecks the ResidualControl of these families against exists_residualControl for compactifiedMap of the same fibreDisc or trineAttachedDisc. That only works because they are equal by definition.
- Same disc representative: fibreRepresentative = Quotient.out, fixed in the published file. Also the same mark, node, scale ε, flow chordFlow A (sideTime upper), chord and labels.
- My Check.lean pins this:
  - pin_weightedResidualL4: the general family is fun node _ hε ↦ compactifiedMap hω d node hε (rfl);
  - pin_stripResidual: stripResidual A m z = mfderiv(1,0) + J(z.2, ·)(mfderiv(0,1) − X_{H(z.2,·)}) (rfl), i.e. the native residual with the datum's own time-dependent J and H.

stripResidual_compactifiedMap_eq (Pointwise.lean:162-190) shows that the Hamiltonian term cancels exactly. It uses the published flow equation (chordFlow_hasMFDerivAt, GeneratorsFlow.lean:83), not a straightened or frozen model. The frozen structure appears only in the hypothesis hd, which says the disc is holomorphic for J frozen at the side time. That is the published property of every required carrier.

### B. THE NORM

(1) The metric is a genuine norm. tameNormSq A t x v = form.eval₂ x v (J(t,x) v) (Tame.lean:43).
- Definiteness comes from StripData.tame (StripCore.lean:33). I proved it again directly from A.tame, without the authors' lemma (Check.lean:96, tameNorm_eq_zero_iff_ref).
- Symmetry comes from invariant plus antisymmetry of the 2-form (Tame.lean:116).
- Homogeneity (Tame.lean:138) and the triangle inequality (Tame.lean:177) hold.
- Collected in Check.lean:114, tameNorm_isNorm.
- residualNorm A m z = tameNorm A z.2 (stripMap m z) (stripResidual A m z). The metric is taken at the strip time of the point and at the actual image point (pinned by rfl, Check.lean:46).

(2) Weight and domain. The weight is exp(δ|s|) for every δ ≥ 0, so it includes the original positive weight, exactly in the form of the native section (Strips.lean:95). The domain is the whole open strip (Main.lean:282-297).

(3) Packaging. ResidualControl.stripLp (Main.lean:291-297) works for every F : Type normed space and every a.e.-strongly measurable f with ‖f‖ ≤ B·exp(δ|s|)·residualNorm a.e. It gives g : StripLp (E := F) 4 with g = f a.e. and ‖g‖ ≤ B·C·K·exp(δ(|node|+1/4))·√ε.

I derived the native-chart case myself (Check.lean:381, native_chart_section_norm_le). Take any c : StripSectionChart A input output 4 δ and any b with c.map b = compactifiedMap hω d node hε. Assume ‖c.frame b w v‖ ≤ B·tameNorm(v) on the open strip, and the chart's own a.e. identity c.sectionMap b = exp(δ|s|) • c.frame b (stripResidual …), which is the SectionRealized clause for b in the core. Then ‖c.sectionMap b‖ ≤ B·K·exp(δ(|node|+1/4))·√ε, with K chosen before node, ε, δ, B, c and b.

Measurability needs no separate hypothesis there: the section is an Lp element, and the framed residual is a.e. equal to it (Check.lean:340-378).

What a consumer must still prove: that its frame is bounded by the datum's metric, at least on the insertion region where R ≠ 0.
- This is not automatic. The SectionRealized frames are compared only with tangentSpaceCastModel, the model-space identification determined by chartAt (Strips.lean:114-115).
- On a general ChartedSpace, chartAt is an arbitrary choice per point. So ‖v‖_E and |v|_t need not be uniformly comparable even on the compact image of the preglue.
- For the concrete sphere products it is a property of their atlases.

My judgement: this is a fair division, not a hidden gap of this action. There is no chart at the preglue yet; the chart is built by the consumer. The intrinsic metric statement plus every dominated representation is the strongest chart-free form of "their retained weighted target norm". The record must say this plainly (M1).

### C. QUANTIFIERS

The quantifier order is ∃ C, ∀ node ε (hε : 0<ε), ε ≤ 1 → ∀ δ ≥ 0 → ∀ B ≥ 0 → ∀ F f … (Main.lean:275-297, 334-339; Pointwise.lean:282-284). C is independent of δ, B and F as well.

What C depends on:
- the datum A (its flow on [0,1] and its metric), the chord, the side and the disc. This enters through the compact sets [0,1] × {(D w, dD_w e) : w ∈ closed disc, |e| ≤ 1} (Flow.lean:253-276, 312-354);
- the absolute transition constant c of the published bump (Coordinate.lean:303);
- K = (8π²+4)^{1/4}.

For a finite family, C is the sum over the members (Main.lean:233).

The node enters only through exp(δ(|node|+1/4)) (Profile.lean:319, Main.lean:285-297).

The rate ε^{1/2} in L⁴ is stated (weightedL4Norm). A genuine Tendsto to 0 along 𝓝[>] 0 is stated for every node and every δ ≥ 0 (Main.lean:289-290).

familyWeightedL4 is the fourth root of the lintegral (pinned, Check.lean:73). residualNorm is not proved measurable. However, the pointwise clause supplies a measurable majorant, and its eLpNorm 4 is ≤ C·K·exp(δ(|node|+1/4))·√ε (Check.lean:405, measurable_majorant). So the outer L⁴ size also tends to zero; this is not only a lower-integral statement.

### D. HYPOTHESES OF THE CLOSING THEOREMS

General theorems: exists_residualControl (Main.lean:334), exists_residualNorm_le_profile (Pointwise.lean:282), exists_weighted_lintegral_residual_le, exists_stripLp_of_le_residualNorm, exists_stripLp_frame_residual.
- Setting: E H M : Type, normed E, [FiniteDimensional ℝ E], I, [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]; form, A : StripData form, L₀ L₁, a chord x, upper.
- Data and hypotheses: hω : form.IsNondegenerate; d : AttachedDisc x upper; hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)).
- Inside the conclusion: 0 < ε ≤ 1 and δ ≥ 0; for the packaging also B ≥ 0, AEStronglyMeasurable f and the domination of f. These are the data of the representation, not assumptions about the residual.
- Nothing else: no assumed bound, decay, chart or frame. exists_stripLp_frame_residual takes the frame Φ and its metric bound as data of the representation, as designed.
- Common version: + [Finite ι] and a family of HolomorphicAttachedDisc (each carries its own holomorphicity).

Carriers (Faces.lean):
- fibrePreglue: hω, hJ : freeze(sideTime) = J (L67).
- stationaryBubblePreglue: hω, h0, h1, the two fixed-boundary-structure identities (L110). The common version adds [Finite (StationaryBubbleAt …)] (L128-131). FloerGeometry (GeometricCounts.lean:29) does not tie pairData to J, so h0 and h1 are genuine but natural hypotheses (the paper's eq. fixed-boundary-structures).
- ordinaryPreglue, every stage including ∅, both sides: no hypothesis. Holomorphicity comes from the published ordinaryFibreDisc_physicalHolomorphic (L153).
- Common ordinary carrier: no hypothesis (L190).
- trineFibrePreglue: no hypothesis (published trineFibreDisc_physicalHolomorphic, L208).
- Common trine carrier: [Finite chords] (L243), or 0 < εL, εL < π (L253).
- trineAttachedDisc and trinePreglue: no hypothesis. Holomorphicity is C.disc.property, the retained disc (L272, L282).

All of this is restated with explicit binders and compiled in Check.lean:158-330.

### E. CARRIER AND COMMON CONTROL

Ordinary stage P(s): one constant for the complete carrier Σ chord, side, fibre element, for every stage including ∅ (Check.lean:232, 243). Finiteness is derived, not assumed:
- published chordFiniteness (ChordFiniteness.lean:100). The empty stage uses P.local_pos and P.local_lt_pi, carried by the family;
- published fibre instances lowerFibre_finite and upperFibre_finite (GraphOrdinaryDiscPotential.lean:50, 58), via boundaryStructure_eq_round.

Trine datum S = F.data a:
- One constant for the complete carrier (all chords, both sides, all fibre elements) under 0 < εL < π.
- Fibre finiteness is published.
- Chord finiteness is the published prescribedHeightChordEquiv, which needs exactly these bounds. They are genuinely necessary: the Hamiltonian is the first-sphere height scaled by εL.
- TrineKleinHilbertHeightFamily does not carry the bounds. Every OrdinaryStageFamily over the same F does (Interfaces.lean:109-110), and I compiled the discharge from such a family (Check.lean:276, trine_complete_of_ordinary).
- The Formalized S-lane actions take the same bounds as parameters of the one selection (NativeTrinePhysicalPhaseSliceInverseFinite.lean:131, 158).
- Judgement: compatible with Formalized for the recorded statement and assumptions, because A2 states them. It is a scale parameter of the selected datum, not an analytic assumption.

General StationaryBubbleAt carrier:
- Per-face control needs no finiteness.
- The common constant assumes [Finite]. This carrier is not one of the required carriers (Q = S or P(s)), so the assumption does not affect the status. The record must say so (M2).

Critical configurations: one constant per configuration, as the record says. They are not a finite carrier and are not required, because the face-pregluing record calls them a direct adapter.

### F. MATHEMATICS (checked independently)

Residual formula. Write u = φ_{t₀→t}(D(w)). The flow equation gives ∂_t u = X_H + dφ(∂_t v), so R = dφ(∂_s v) + J_t dφ(∂_t v), with v = D∘w. The chain rule within the closed disc holds at every open-strip point, including insertion points on the unit circle (Pointwise.lean:95-110). This is correct.

Core (|ζ| < 1/8):
- w = mark·(ζ − iε)/(ζ + iε) is holomorphic, so ∂_t w = i ∂_s w (Coordinate.lean:261).
- The insertion point is interior because im ζ > 0, so the published Cauchy–Riemann equation gives dD(i a) = J_{t₀} dD(a) (Pointwise.lean:254-274).
- Hence R = flowDefect(ξ) = dφ ξ + J_t dφ(J_{t₀} ξ), with ξ = dD(a). It vanishes at t = t₀ because φ_{t₀} = id and J² = −1 (Flow.lean:155).

The |t − t₀| factor:
- f(t) = |flowDefect|²_t is smooth on TM × ℝ (Flow.lean:203).
- f(t) ≥ 0 for every real t. The datum, J_t and the flow are defined for all t ∈ ℝ, and tame holds for all t.
- f(t₀) = 0, so t₀ ∈ {0,1} is a global minimum on ℝ and f'(t₀) = 0, even at an endpoint time (Flow.lean:50-52).
- |f''| ≤ B on the compact set S × [0,1]. S, the disc's tangent image, is compact: closed disc × closed unit ball under the continuous tangentMapWithin (Flow.lean:291).
- The mean value theorem on f', then monotonicity, gives f ≤ (B/2)(t − t₀)² for t ∈ [0,1]. The segment between t and t₀ stays in [0,1] (Flow.lean:44-98).
- Homogeneity extends this to all a. Hence |R| ≤ √K₁·|a|·im ζ, with |a| = 2ε/(re² + (im+ε)²) and im ζ = |t − t₀|. Correct.

Transition (1/8 ≤ |ζ| < 1/4):
- |ζ + iεβ| ≥ |ζ| ≥ 1/8, because im ζ ≥ 0 and εβ ≥ 0. Every term of the derivative of the cutoff Cayley map carries a factor ε, so |a|, |b| ≤ cε.
- Compactness bounds the transport, and J_t is an isometry (from invariant).
- So |R| ≤ 2c√K₂ ε. Correct.

Far region (|ζ| ≥ 1/4): the derivative of the bump vanishes there, even at |ζ| = 1/4, so R = dφ(0) + J dφ(0) = 0. Correct; this is the chord.

L⁴ bound:
- (εy/(x²+(y+ε)²) + ε)⁴ ≤ 8(εy/(x²+y²+ε²))⁴ + 8ε⁴.
- Then y⁴ ≤ (x²+y²+ε²)² and (x²+y²+ε²)² ≥ (x²+ε²)(y²+ε²), so the first term is ≤ 8·[ε²/(x²+ε²)]·[ε²/(y²+ε²)].
- Each Cauchy kernel integrates to at most πε.
- The 8ε⁴ term lives on |s − node| < 1/4, of area 1/2, and 4ε⁴ ≤ 4ε² for ε ≤ 1.
- Total: (8π²+4)ε². Correct.
- Without the im ζ factor the L⁴ norm would grow like ε^{−1/2}. So the factor is essential, and it is correctly obtained.

Nothing beyond what the datum gives is used: tame, invariant, the antisymmetry of the 2-form, nondegeneracy (to define X_H and the flow), the joint smoothness of J, and compactness of M. Closedness of the form and symplecticity of the flow are not used. I confirmed this by reading Tame.lean and Flow.lean.

### G. MANUSCRIPT AND LITERATURE

s2_flows_bridgeless_graphs.tex:
- Lines 761-768 require fixed boundary structures J_{s,0} = J_P and J_{s,1} = J_Q, "so all boundary bubbles use the fixed structures". That is exactly the hypothesis hd, discharged by the published carrier theorems.
- Lines 770-791: by monotone Floer theory (Oh93, Oh95), the boundary of the index-two moduli consists of broken strips and Maslov-two discs ("gluing multiplies their weights").
- Gluing a stationary strip to a Maslov-two disc needs a pregluing, a small residual, a uniform right inverse and a quadratic estimate. This action is the small-residual step that face-pregluing--disc-corrections consumes.

Norm adequacy:
- The project's retained exponent is 4. StripSectionChart … 4 and StripLp … 4 are the dominant usage, and AdmissibleExponent means 2 < p < ∞.
- For p = 4 and any conformal metric λ²|dz|² with λ ≥ 1, such as the bubble-rescaled metric near the node, ∫|R|⁴_λ dA_λ = ∫λ^{2−4}|R|⁴ ≤ ∫|R|⁴. So the plain bound implies the rescaled one.
- In bubble coordinates w = ζ/ε the core profile becomes ε·im w/|w+i|², so the rescaled residual is O(ε).
- A target weight larger than 1 near the node (for example a neck weight) is not covered by the L⁴ clause. The recorded pointwise clause lets the consumer integrate its own weight.
- So this is not a risk for this action, but it is a point for uniform-right-inverse to fix its norm against.

### H. COMPILED CHECK

File: research/agents/disc_residual/referee/Check.lean (605 lines). It imports only JainFirst.Unconditional.DiscResidual.Faces.

Contents:
1. Pins (rfl) of residualNorm, stripResidual, profile, profileLpConst = (8π²+4)^{1/4}, familyWeightedL4 and weightedResidualL4.
2. tameNorm_eq_zero_iff_ref, proved directly from A.tame, and tameNorm_isNorm.
3. residualControl_iff_flat: ResidualControl is equivalent to the flat conjunction of its seven clauses.
4. Explicit-binder restatements:
   - general_flat: the conclusion is written flat, with the metric unfolded to sqrt(ω(R, J R)), the profile unfolded, the constant (8π²+4)^{1/4}, support for |s−node| ≥ 1/4, Tendsto and StripLp;
   - general_common;
   - ordinary_single, ordinary_complete (every chord, side and fibre element), ordinary_complete_empty;
   - trine_single, trine_complete (0<εL<π), trine_complete_of_ordinary (bounds from P.local_pos and P.local_lt_pi), trine_critical;
   - stationary_single (h0, h1), stationary_common ([Finite], h0, h1).
5. framed_section_norm_le_aux and native_chart_section_norm_le: the native chart section bound for a frame bounded by the metric.
6. measurable_majorant: a measurable majorant with eLpNorm 4 ≤ C·K·exp(δ(|node|+1/4))·√ε.
7. 52 enforced #guard_msgs/#print axioms. They cover all 23 referee theorems and 29 author theorems: every closing theorem of Main and Faces, plus stripResidual_compactifiedMap_eq(_zero), exists_disc_flowDefect/Transport_bound, lintegral_profile_pow_four_le, exists_stripLp_of_le_weighted_profile, fderiv_discCoordinate_core_cauchyRiemann, exists_fderiv_discCoordinate_transition_bound and tameNormSq_eq_zero_iff.
   All give exactly [propext, Classical.choice, Quot.sound]. The unguarded print output is kept in referee/axioms_print.txt.

### I. RECORD TEXTS (PROPOSED_RECORD.txt), sentence by sentence

Correct as written: §0; §1; §2; E1; E2; E3; E4; E5 (see L2); E6 (see L3); E7 except its last sentence; E8; E9 except its second sentence; E10 except "for every theorem"; A1; A2 except the missing [Finite]; §5; §6; §7. I checked each against the Lean cited above.

M1 (E9, second sentence; also referenced from E3). Replace with:
"A consumer that measures the residual in a chart frame must prove that its frame is bounded by the datum's metric on the insertion region: the frames of a native strip chart (StripSectionChart.SectionRealized) are compared only with the model identification tangentSpaceCastModel, and the comparison of that identification with the datum's metric along the preglue is not proved here (it depends on the charts of M). Given that frame bound, `stripLp` bounds the chart's weighted section in StripLp 4; for a realized chart at a core point whose map is the preglue, measurability follows from the chart's own a.e. section identity."

M2 (A2, and the last sentence of E7). Replace A2 with:
"(A2) For the trine datum S = F.data a the common constant over the complete carrier uses the bounds 0 < εL < π of the local scale (carried by every ordinary family over the same F as local_pos and local_lt_pi). For a general StationaryBubbleAt carrier, which is not one of the required carriers of Q, the two fixed-boundary-structure identities are hypotheses, and its common constant also assumes the carrier finite ([Finite (StationaryBubbleAt …)])."
In E7 replace "with one constant for a finite carrier." with "with one constant for a carrier assumed finite ([Finite] is a hypothesis there)."

M3 (E10). It says "enforced three-axiom guards in Audit.lean for every theorem". That is false for the 73 theorems of Coordinate and Profile, which have no individual guard; they are covered only through the final theorems that use them. Replace with:
"enforced three-axiom guards in Audit.lean for all 105 theorems of Tame, Flow, Pointwise, Main and Faces (the Coordinate and Profile theorems are covered through the final theorems that use them; the referee check guards the main ones directly)".

L1 (E1). Replace "on a compact manifold" with "on a compact boundaryless manifold modelled on a finite-dimensional space, with nondegenerate form". Similarly, add "finite-dimensional model" to the §6 source check of exists_residualControl.

L2 (E5). Replace "nonnegative and zero at t₀, so its first t-derivative vanishes there" with "nonnegative for every real t (the datum and its flow are defined for all t) and zero at t₀ ∈ {0,1}, so t₀ is a minimum on ℝ and its first t-derivative vanishes there".

L3 (E6). Replace "a product of two Cauchy kernels plus ε⁴ on a set of area at most 1/2" with "8 times a product of two Cauchy kernels plus 8ε⁴ on the band |s − node| < 1/4 (area 1/2)".

L4 (E2).
- weightedL4 and stripLp hold for 0 < ε ≤ 1, δ ≥ 0, B ≥ 0; say so.
- "is an element of" should read "has a representative g ∈ StripLp (E := F) 4, g = f a.e.,".

L5 (A1). Add: "nor on δ".

L6. Optionally note that the weighted L⁴ clause is a lintegral of a function not proved measurable. The pointwise clause supplies a measurable majorant with the same eLpNorm bound (referee measurable_majorant), so the outer L⁴ norm also tends to zero.

### J. HYGIENE

- No sorry, axiom, native_decide, unsafe or admit in the 8 files (grep).
- git status: only untracked files; no tracked file modified.
- The Audit module enforces 105 #guard_msgs on #print axioms, covering every theorem of Tame (28), Flow (24), Pointwise (22), Main (14) and Faces (17), all with exactly the three axioms. Coordinate and Profile are not individually guarded (M3).
- check_receipts.py JainFirst/Unconditional/DiscResidual: "8 modules, all match, 0 stale". These are strict builds (lean -DwarningAsError=true), and each current source_sha256 equals the receipt hash:

    module           built at                    sha256 prefix
    Tame             07:37:55                    6e6f09ca
    Coordinate       07:39:33                    aa4217e9
    Flow             07:45:57                    5adebc5c
    Profile          07:47:27                    382f454a
    Pointwise        07:54:35                    fe0e2ba8
    Main             08:05:13                    3538805b
    Faces            08:10:46                    9144f9ba
    Audit            08:12:17                    bb6f9ca0

  The build order is consistent with the imports.

### K. STATUS

Formalized is justified after M1 to M3.

What is proved, for the published preglues of every required carrier, with one constant chosen before the node, the scale and the weight:
- The original residual vanishes for |ζ| ≥ 1/4.
- Its norm in the datum's metric is ≤ C·profile.
- The weighted L⁴ norm, for every δ ≥ 0, is ≤ C·K·exp(δ(|node|+1/4))·√ε and tends to 0 as ε → 0⁺.
- Every representation dominated by B·exp(δ|s|)·residualNorm is a StripLp 4 element with the same O(√ε) bound.

Which carriers:
- Ordinary P(s), every stage including ∅: complete carrier, no hypothesis.
- Trine S: per fibre element with no hypothesis; complete carrier under 0 < εL < π.
- Retained critical discs: per configuration.

Not covered, and stated in the record: the comparison of a native chart frame with the datum's metric, which belongs to the consumer.

### FINDINGS SUMMARY
H: none.
M1: E9 must state the chart-frame / tangentSpaceCastModel obligation (exact text above).
M2: A2 and E7 must state [Finite] for the general StationaryBubbleAt common constant (exact text above).
M3: E10's "every theorem" guard claim is inaccurate (exact text above).
L1 to L6: optional wording (above).

### RECEIPT OF MY CHECK
2026-12-07T08:29:21+0100  leanq check  research/agents/disc_residual/referee/Check.lean  agent discref
exit 0, elapsed 32.4 s, lean -j 1 -M8192 -DwarningAsError=true
source_sha256 778110a1c1da0c65c30dcdfe4da960032c6d7a0da4ddbf97cf07c54dc9074199
52 enforced axiom guards; no output, no warnings.
Earlier drafts: 08:27:38 exit 1 (identifier fixes); 08:28:38 exit 0 (unguarded prints, now in axioms_print.txt).

### Corrections applied by the coordinator

- **M1** applied: the evidence has the referee's text on what a consumer still owes (the bound of its frame by the
  datum's metric on the insertion region; measurability from the chart's own section identity).
- **M2** applied: the assumptions have the referee's text (the trine bounds 0 < εL < π and their source; the general
  `StationaryBubbleAt` carrier is not a required carrier, its two identities and the finiteness of its common
  constant are hypotheses), and the evidence says the carrier is assumed finite there.
- **M3** resolved by a change of fact, after the report: the coordinator added the audit module `AuditPlane.lean`
  (strict build, receipt), which enforces the three standard axioms for all 73 public theorems of `Coordinate.lean`
  and `Profile.lean`. The evidence gives the two counts (105 in `Audit.lean`, 73 in `AuditPlane.lean`). The referee
  did not review this ninth module; it contains only `#guard_msgs` checks.
- **L1**–**L5** applied (the setting named in full, "nonnegative for every real t", the factor 8 in the profile
  inequality, the ranges of ε, δ, B and the representative in `StripLp`, independence of δ). **L6** applied as one
  sentence on the measurable majorant, citing the referee's check.
