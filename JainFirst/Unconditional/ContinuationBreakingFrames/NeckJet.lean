module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Uniform first-derivative control of the straightened preglues (roadmap R1)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
neck layer (PLAN.txt, roadmap item R1).

Fix a smooth embedding `i : M → A` of the target into a finite-dimensional vector space. The
straightened preglue `C.straight (negativeBreakingPreglue C w u R)` is, on the buffered splice band
`|s + R/2| ≤ 2`, the chart splice `ψ.symm (β(s + R/2) • ψ û(s + R, t) + β(-(s + R/2)) • ψ ŵ(s, t))`,
left of it the translate `û(· + R)` and right of it `ŵ`. In ambient coordinates the band formula is
ONE fixed map `chartSpliceMap g h` (`g = i ∘ ψ.symm`, `h = ψ ∘ ρ` for a smooth retraction `ρ` of
`i`) evaluated at `((s + R/2, t), i û(s + R, t), i ŵ(s, t))`, and for long necks these arguments lie in
ONE compact set on which `chartSpliceMap g h` is smooth. Hence:

* `exists_negative_straight_fderiv_bound`, `exists_positive_straight_fderiv_bound`: if the two
  straightened pieces have bounded ambient first derivative on the closed strip, so has the
  straightened preglue, with ONE bound for all large `R`;
* `contDiffOn_straight_ambient`: the ambient straightened map of a smooth compactified map is
  smooth on the closed strip.

The weight plays no role here (pointwise, unweighted quantities only).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport
  (uniqueDiffOn_closedStrip' hasFDerivWithinAt_translate)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "β" => TauCeti.Floer.pregluingCutoff

/-! ## The fixed chart splice map -/

section SpliceMap

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The chart splice read in ambient coordinates: `g (β(s) • h p + β(-s) • h q)` at
`((s, t), p, q)`. -/
def chartSpliceMap (g : V → A) (h : A → V) (p : Point × A × A) : A :=
  g (β p.1.1 • h p.2.1 + β (-p.1.1) • h p.2.2)

/-- **The fixed splice map has bounded derivative on the compact band set.** For `g` smooth on an
open set containing `closedBall 0 (2ε)`, `h` smooth on an open set containing the compact set `K'`
on which `‖h‖ ≤ ε`, the map `chartSpliceMap g h` is differentiable with derivative bounded by one
constant on `([-2, 2] × [0, 1]) × K' × K'`. -/
theorem exists_chartSpliceMap_bound [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
    {g : V → A} {h : A → V} {T : Set V} {O : Set A} (hT : IsOpen T) (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g T) (hh : ContDiffOn ℝ ∞ h O) {K' : Set A} (hK' : IsCompact K')
    (hK'O : K' ⊆ O) {ε : ℝ} (hball : closedBall (0 : V) (2 * ε) ⊆ T)
    (hsmall : ∀ p ∈ K', ‖h p‖ ≤ ε) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ p ∈ (Icc (-2 : ℝ) 2 ×ˢ Width) ×ˢ K' ×ˢ K',
      DifferentiableAt ℝ (chartSpliceMap g h) p ∧ ‖fderiv ℝ (chartSpliceMap g h) p‖ ≤ Cs := by
  let comb : Point × A × A → V := fun p ↦ β p.1.1 • h p.2.1 + β (-p.1.1) • h p.2.2
  let U₀ : Set (Point × A × A) := (univ : Set Point) ×ˢ (O ×ˢ O)
  have hU₀ : IsOpen U₀ := isOpen_univ.prod (hO.prod hO)
  have hβ : ContDiff ℝ ∞ β := TauCeti.Floer.contDiff_pregluingCutoff (n := ⊤)
  have hβ₁ : ContDiff ℝ ∞ (fun p : Point × A × A ↦ β p.1.1) := hβ.comp contDiff_fst.fst
  have hβ₂ : ContDiff ℝ ∞ (fun p : Point × A × A ↦ β (-p.1.1)) := hβ.comp contDiff_fst.fst.neg
  have hh₁ : ContDiffOn ℝ ∞ (fun p : Point × A × A ↦ h p.2.1) U₀ :=
    hh.comp contDiff_snd.fst.contDiffOn (fun p hp ↦ hp.2.1)
  have hh₂ : ContDiffOn ℝ ∞ (fun p : Point × A × A ↦ h p.2.2) U₀ :=
    hh.comp contDiff_snd.snd.contDiffOn (fun p hp ↦ hp.2.2)
  have hcomb : ContDiffOn ℝ ∞ comb U₀ :=
    (hβ₁.contDiffOn.smul hh₁).add (hβ₂.contDiffOn.smul hh₂)
  let U : Set (Point × A × A) := U₀ ∩ comb ⁻¹' T
  have hU : IsOpen U := hcomb.continuousOn.isOpen_inter_preimage hU₀ hT
  have hG : ContDiffOn ℝ ∞ (chartSpliceMap g h) U :=
    hg.comp (hcomb.mono inter_subset_left) (fun p hp ↦ hp.2)
  let Kc : Set (Point × A × A) := (Icc (-2 : ℝ) 2 ×ˢ Width) ×ˢ K' ×ˢ K'
  have hKc : IsCompact Kc := (isCompact_Icc.prod isCompact_Icc).prod (hK'.prod hK')
  have hKcU : Kc ⊆ U := by
    intro p hp
    refine ⟨⟨mem_univ _, hK'O hp.2.1, hK'O hp.2.2⟩, hball ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 := TauCeti.Floer.pregluingCutoff_nonneg p.1.1
    have h2 := TauCeti.Floer.pregluingCutoff_le_one p.1.1
    have h3 := TauCeti.Floer.pregluingCutoff_nonneg (-p.1.1)
    have h4 := TauCeti.Floer.pregluingCutoff_le_one (-p.1.1)
    have ha := hsmall _ hp.2.1
    have hb := hsmall _ hp.2.2
    calc ‖β p.1.1 • h p.2.1 + β (-p.1.1) • h p.2.2‖
        ≤ β p.1.1 * ‖h p.2.1‖ + β (-p.1.1) * ‖h p.2.2‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_smul, Real.norm_of_nonneg (by assumption)]
      _ ≤ 1 * ε + 1 * ε := add_le_add
          (mul_le_mul h2 ha (norm_nonneg _) zero_le_one)
          (mul_le_mul h4 hb (norm_nonneg _) zero_le_one)
      _ = 2 * ε := by ring
  have hcont : ContinuousOn (fderiv ℝ (chartSpliceMap g h)) U :=
    hG.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨Cs, hCs⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKcU)
  refine ⟨max Cs 0, le_max_right _ _, fun p hp ↦ ⟨?_, (hCs p hp).trans (le_max_left _ _)⟩⟩
  exact (hG.differentiableOn (by simp) p (hKcU hp)).differentiableAt (hU.mem_nhds (hKcU hp))

/-- The derivative of the splice argument `z ↦ ((z.1 + c, z.2), a z, b z)` is bounded by
`1 + ‖Da‖ + ‖Db‖`, and the chain rule applies. -/
theorem norm_fderivWithin_chartSplice_le {G : Point × A × A → A} {a b : Point → A} (c : ℝ)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hG : DifferentiableAt ℝ G ((z.1 + c, z.2), a z, b z))
    (ha : DifferentiableWithinAt ℝ a Floer.closedStrip z)
    (hb : DifferentiableWithinAt ℝ b Floer.closedStrip z) :
    ‖fderivWithin ℝ (fun w ↦ G ((w.1 + c, w.2), a w, b w)) Floer.closedStrip z‖ ≤
      ‖fderiv ℝ G ((z.1 + c, z.2), a z, b z)‖ *
        (1 + ‖fderivWithin ℝ a Floer.closedStrip z‖ + ‖fderivWithin ℝ b Floer.closedStrip z‖) := by
  have hτ : HasFDerivAt (fun w : Point ↦ (w.1 + c, w.2)) (ContinuousLinearMap.id ℝ Point) z := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) z).add_const ((c, 0) : Point)
    have he : (fun w : Point ↦ id w + (c, 0)) = fun w ↦ (w.1 + c, w.2) := by
      funext w; ext <;> simp
    rwa [he] at h
  let La := fderivWithin ℝ a Floer.closedStrip z
  let Lb := fderivWithin ℝ b Floer.closedStrip z
  have hF : HasFDerivWithinAt (fun w : Point ↦ ((w.1 + c, w.2), a w, b w))
      ((ContinuousLinearMap.id ℝ Point).prod (La.prod Lb)) Floer.closedStrip z :=
    hτ.hasFDerivWithinAt.prodMk (ha.hasFDerivWithinAt.prodMk hb.hasFDerivWithinAt)
  have hcomp := hG.hasFDerivAt.comp_hasFDerivWithinAt z hF
  change HasFDerivWithinAt (fun w ↦ G ((w.1 + c, w.2), a w, b w)) _ Floer.closedStrip z at hcomp
  rw [hcomp.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
    Prod.norm_def]
  have h1 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Point)
  have h2 := norm_nonneg La
  have h3 := norm_nonneg Lb
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

end SpliceMap

/-! ## The ambient straightened map -/

section Straight

variable {E H M A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}

/-- The ambient straightened map of a smooth compactified map is smooth on the closed strip. -/
theorem contDiffOn_straight_ambient (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (m : C(Square, M))
    (hm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (fun z ↦ i (C.straight m z)) Floer.closedStrip :=
  ((i.contMDiff.comp_contMDiffOn (C.straight_smooth m hm)).contDiffOn).mono
    (fun _ hz ↦ ⟨mem_univ _, hz⟩)

end Straight

/-! ## The negative breaking -/

section Negative

variable {E H M A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- **Band convergence (negative breaking).** For every `ε > 0` and all large `R`, on the buffered
band `|s + R/2| ≤ 2` both straightened pieces lie in the chord chart with chart values `< ε`. -/
theorem eventually_negativeBand_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : Point, z.2 ∈ Width → |z.1 + R / 2| ≤ 2 →
      C.straight u.map (z + (R, 0)) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (z + (R, 0)))‖ < ε ∧
      C.straight w.map z ∈ C.chart.source ∧ ‖C.chart (C.straight w.map z)‖ < ε := by
  obtain ⟨S, hS⟩ := exists_atTop_small C (C.tendsto_straight_atTop u.map u.atInput) hε
  obtain ⟨S', hS'⟩ := exists_atBot_small C (C.tendsto_straight_atBot w.map w.atOutput) hε
  filter_upwards [eventually_ge_atTop (2 * S + 4), eventually_ge_atTop (4 - 2 * S')] with R hR hR'
  intro z hz2 hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hu := hS (z.1 + R) (by linarith) z.2 hz2
  have hw := hS' z.1 (by linarith) z.2 hz2
  have he : z + (R, 0) = (z.1 + R, z.2) := Prod.ext rfl (add_zero z.2)
  rw [he]
  exact ⟨hu.1, hu.2, hw.1, hw.2⟩

/-- **Uniform C¹ neck control (negative breaking).** If the ambient straightened pieces `i ∘ û`,
`i ∘ ŵ` have derivative bounded by `Bu`, `Bw` on the closed strip, then ONE bound `B` controls the
derivative of the ambient straightened preglue on the whole closed strip for all large `R`. -/
theorem exists_negative_straight_fderiv_bound [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hcol : NegativeExactCollar K lower upper P L₀ L₁)
    {Bu Bw : ℝ}
    (hu : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip z‖ ≤ Bu)
    (hw : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight w.map z)) Floer.closedStrip z‖ ≤ Bw) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight (negativeBreakingPreglue C w u R) z))
        Floer.closedStrip z‖ ≤ B := by
  let _ : Nonempty M := ⟨w.map (chordStart, chordStart)⟩
  let ψ := C.chart
  obtain ⟨W, hW, hrange, -, ρ, hρ, hρi⟩ := i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let g : V → A := fun v ↦ i (ψ.toOpenPartialHomeomorph.symm v)
  have hg : ContDiffOn ℝ ∞ g ψ.target :=
    (i.contMDiff.comp_contMDiffOn ψ.contMDiffOn_invFun).contDiffOn
  let O : Set A := W ∩ ρ ⁻¹' ψ.source
  have hO : IsOpen O := hρ.continuousOn.isOpen_inter_preimage hW ψ.open_source
  let h : A → V := fun a ↦ ψ (ρ a)
  have hh : ContDiffOn ℝ ∞ h O :=
    (ψ.contMDiffOn_toFun.comp (hρ.mono inter_subset_left) (fun a ha ↦ ha.2)).contDiffOn
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  have hsymm : ContinuousOn ψ.toOpenPartialHomeomorph.symm (closedBall (0 : V) ε) :=
    ψ.toOpenPartialHomeomorph.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hball)
  let K₁ : Set M := ψ.toOpenPartialHomeomorph.symm '' closedBall (0 : V) ε
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).image_of_continuousOn hsymm
  let K' : Set A := i '' K₁
  have hK' : IsCompact K' := hK₁.image i.contMDiff.continuous
  have hball' : ∀ v ∈ closedBall (0 : V) ε, v ∈ ψ.target :=
    fun v hv ↦ hball (closedBall_subset_closedBall (by linarith) hv)
  have hK'O : K' ⊆ O := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨hrange (mem_range_self _), ?_⟩
    change ρ (i (ψ.toOpenPartialHomeomorph.symm v)) ∈ ψ.source
    rw [hρi]
    exact ψ.toOpenPartialHomeomorph.map_target (hball' v hv)
  have hsmall : ∀ p ∈ K', ‖h p‖ ≤ ε := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ‖ψ (ρ (i (ψ.toOpenPartialHomeomorph.symm v)))‖ ≤ ε
    rw [hρi]
    change ‖ψ.toOpenPartialHomeomorph (ψ.toOpenPartialHomeomorph.symm v)‖ ≤ ε
    rw [ψ.toOpenPartialHomeomorph.right_inv (hball' v hv)]
    exact mem_closedBall_zero_iff.mp hv
  obtain ⟨Cs, hCs0, hCs⟩ := exists_chartSpliceMap_bound ψ.open_target hO hg hh hK' hK'O hball hsmall
  have hmemK' : ∀ q : M, q ∈ ψ.source → ‖ψ q‖ < ε → i q ∈ K' := by
    intro q hq hq'
    refine ⟨q, ⟨ψ q, mem_closedBall_zero_iff.mpr hq'.le, ?_⟩, rfl⟩
    exact ψ.toOpenPartialHomeomorph.left_inv hq
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  have hdu : ∀ z ∈ Floer.closedStrip,
      DifferentiableWithinAt ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip z :=
    fun z hz ↦ (contDiffOn_straight_ambient C i u.map u.smooth).differentiableOn (by simp) z hz
  have hdw : ∀ z ∈ Floer.closedStrip,
      DifferentiableWithinAt ℝ (fun z ↦ i (C.straight w.map z)) Floer.closedStrip z :=
    fun z hz ↦ (contDiffOn_straight_ambient C i w.map w.smooth).differentiableOn (by simp) z hz
  -- the translated piece
  have htr (R : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
      HasFDerivWithinAt (fun z' ↦ i (C.straight u.map (z' + (R, 0))))
        (fderivWithin ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip (z.1 + R, z.2))
        Floer.closedStrip z := by
    have he : (fun z' : Point ↦ i (C.straight u.map (z' + (R, 0)))) =
        fun z' ↦ (fun z ↦ i (C.straight u.map z)) (z'.1 + R, z'.2) := by
      funext z'
      rw [show z' + (R, 0) = (z'.1 + R, z'.2) from Prod.ext rfl (add_zero z'.2)]
    rw [he]
    exact hasFDerivWithinAt_translate R (hdu _ hz)
  refine ⟨max (max Bu Bw) (Cs * (1 + max Bu 0 + max Bw 0)), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeBand_small C w u hε] with R hR hB
  have hA := hR₀.at_length R hR
  let f : Point → A := fun z ↦ i (C.straight (negativeBreakingPreglue C w u R) z)
  have hstr (m : C(Square, M)) (z : Point) : C.straight m z = C.back z.2 (stripMap m z) := rfl
  have hF1 : ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
      f z = i (C.straight u.map (z + (R, 0))) := by
    intro z hz h1
    change i (C.straight _ z) = _
    rw [hstr, hstr, hA.beyond z hz h1]
    simp
  have hF2 : ∀ z ∈ Floer.closedStrip, -(R / 2) + 1 ≤ z.1 → f z = i (C.straight w.map z) := by
    intro z hz h1
    change i (C.straight _ z) = _
    rw [hstr, hstr, hA.central z hz h1]
  let G := chartSpliceMap g h
  have hF3 : ∀ z ∈ Floer.closedStrip, |z.1 + R / 2| ≤ 2 →
      f z = G ((z.1 + R / 2, z.2), i (C.straight u.map (z + (R, 0))), i (C.straight w.map z)) := by
    intro z hz h2
    obtain ⟨hus, -, hws, -⟩ := hB z hz h2
    change _ = i (ψ.toOpenPartialHomeomorph.symm
      (β (z.1 + R / 2) • ψ (ρ (i (C.straight u.map (z + (R, 0))))) +
        β (-(z.1 + R / 2)) • ψ (ρ (i (C.straight w.map z)))))
    rw [hρi, hρi]
    by_cases hl : z.1 + R / 2 ≤ -1
    · rw [hF1 z hz (by linarith), TauCeti.Floer.pregluingCutoff_of_le_neg_one hl,
        TauCeti.Floer.pregluingCutoff_of_one_le (by linarith), one_smul, zero_smul, add_zero]
      change _ = i (ψ.toOpenPartialHomeomorph.symm (ψ.toOpenPartialHomeomorph _))
      rw [ψ.toOpenPartialHomeomorph.left_inv hus]
    by_cases hr : 1 ≤ z.1 + R / 2
    · rw [hF2 z hz (by linarith), TauCeti.Floer.pregluingCutoff_of_one_le hr,
        TauCeti.Floer.pregluingCutoff_of_le_neg_one (by linarith), one_smul, zero_smul, zero_add]
      change _ = i (ψ.toOpenPartialHomeomorph.symm (ψ.toOpenPartialHomeomorph _))
      rw [ψ.toOpenPartialHomeomorph.left_inv hws]
    have hwin : |z.1 + R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    change i (C.back z.2 (stripMap (negativeBreakingPreglue C w u R) z)) = _
    rw [hA.formula z hz]
    unfold ChordFlowCoordinates.negativeFormula
    rw [C.back_flow, C.negativeSplice_window w.map u.map hwin]
  intro z hz
  change ‖fderivWithin ℝ f Floer.closedStrip z‖ ≤ _
  by_cases hband : |z.1 + R / 2| < 3 / 2
  · -- on the band: the fixed splice map
    have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦
        G ((z'.1 + R / 2, z'.2), i (C.straight u.map (z' + (R, 0))), i (C.straight w.map z')) := by
      have hO' : IsOpen {z' : Point | |z'.1 + R / 2| < 3 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.add continuous_const)) continuous_const
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hband)]
        with z' hz' hz''
      exact hF3 z' hz' (le_of_lt (lt_of_lt_of_le hz'' (by norm_num)))
    rw [hev.fderivWithin_eq_of_mem hz]
    obtain ⟨hus, hun, hws, hwn⟩ := hB z hz (le_of_lt (lt_of_lt_of_le hband (by norm_num)))
    have hmem : ((z.1 + R / 2, z.2), i (C.straight u.map (z + (R, 0))), i (C.straight w.map z)) ∈
        (Icc (-2 : ℝ) 2 ×ˢ Width) ×ˢ K' ×ˢ K' := by
      obtain ⟨b₁, b₂⟩ := abs_lt.mp hband
      exact ⟨⟨⟨by linarith, by linarith⟩, hz⟩, hmemK' _ hus hun, hmemK' _ hws hwn⟩
    obtain ⟨hGd, hGb⟩ := hCs _ hmem
    have hdtr : DifferentiableWithinAt ℝ (fun z' ↦ i (C.straight u.map (z' + (R, 0))))
        Floer.closedStrip z := (htr R hz).differentiableWithinAt
    have hb := norm_fderivWithin_chartSplice_le (G := G) (R / 2) hz hGd hdtr (hdw z hz)
    rw [(htr R hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)] at hb
    have hz' : ((z.1 + R, z.2) : Point) ∈ Floer.closedStrip := hz
    have e1 := (hu _ hz').trans (le_max_left Bu 0)
    have e2 := (hw z hz).trans (le_max_left Bw 0)
    refine hb.trans ((mul_le_mul hGb ?_ (by positivity) hCs0).trans (le_max_right _ _))
    linarith
  rcases lt_abs.mp (not_lt.mp hband |>.trans_lt' (by norm_num : (1 : ℝ) < 3 / 2)) with h1 | h1
  · -- right of the band: the fixed `ŵ`
    have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦ i (C.straight w.map z') := by
      have hlt : -(R / 2) + 1 < z.1 := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt continuous_fst.continuousAt hlt)] with z' hz' hz''
      exact hF2 z' hz' hz''.le
    rw [hev.fderivWithin_eq_of_mem hz]
    exact (hw z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  · -- left of the band: the fixed translate `û(· + R)`
    have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦ i (C.straight u.map (z' + (R, 0))) := by
      have hlt : z.1 < -(R / 2) - 1 := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually_lt continuousAt_const hlt)] with z' hz' hz''
      exact hF1 z' hz' hz''.le
    rw [hev.fderivWithin_eq_of_mem hz, (htr R hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    have hz' : ((z.1 + R, z.2) : Point) ∈ Floer.closedStrip := hz
    exact (hu _ hz').trans ((le_max_left _ _).trans (le_max_left _ _))

end Negative

/-! ## The positive breaking -/

section Positive

variable {E H M A V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- **Band convergence (positive breaking).** For every `ε > 0` and all large `R`, on the buffered
band `|s - R/2| ≤ 2` both straightened pieces lie in the chord chart with chart values `< ε`. -/
theorem eventually_positiveBand_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : Point, z.2 ∈ Width → |z.1 - R / 2| ≤ 2 →
      C.straight w.map z ∈ C.chart.source ∧ ‖C.chart (C.straight w.map z)‖ < ε ∧
      C.straight u.map (z - (R, 0)) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (z - (R, 0)))‖ < ε := by
  obtain ⟨S, hS⟩ := exists_atTop_small C (C.tendsto_straight_atTop w.map w.atInput) hε
  obtain ⟨S', hS'⟩ := exists_atBot_small C (C.tendsto_straight_atBot u.map u.atOutput) hε
  filter_upwards [eventually_ge_atTop (2 * S + 4), eventually_ge_atTop (4 - 2 * S')] with R hR hR'
  intro z hz2 hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  have hw := hS z.1 (by linarith) z.2 hz2
  have hu := hS' (z.1 - R) (by linarith) z.2 hz2
  have he : z - (R, 0) = (z.1 - R, z.2) := Prod.ext rfl (sub_zero z.2)
  rw [he]
  exact ⟨hw.1, hw.2, hu.1, hu.2⟩

/-- **Uniform C¹ neck control (positive breaking).** If the ambient straightened pieces `i ∘ ŵ`,
`i ∘ û` have derivative bounded by `Bw`, `Bu` on the closed strip, then ONE bound `B` controls the
derivative of the ambient straightened preglue on the whole closed strip for all large `R`. -/
theorem exists_positive_straight_fderiv_bound [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hcol : PositiveExactCollar K lower upper P L₀ L₁)
    {Bu Bw : ℝ}
    (hu : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip z‖ ≤ Bu)
    (hw : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight w.map z)) Floer.closedStrip z‖ ≤ Bw) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ i (C.straight (positiveBreakingPreglue C w u R) z))
        Floer.closedStrip z‖ ≤ B := by
  let _ : Nonempty M := ⟨w.map (chordStart, chordStart)⟩
  let ψ := C.chart
  obtain ⟨W, hW, hrange, -, ρ, hρ, hρi⟩ := i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let g : V → A := fun v ↦ i (ψ.toOpenPartialHomeomorph.symm v)
  have hg : ContDiffOn ℝ ∞ g ψ.target :=
    (i.contMDiff.comp_contMDiffOn ψ.contMDiffOn_invFun).contDiffOn
  let O : Set A := W ∩ ρ ⁻¹' ψ.source
  have hO : IsOpen O := hρ.continuousOn.isOpen_inter_preimage hW ψ.open_source
  let h : A → V := fun a ↦ ψ (ρ a)
  have hh : ContDiffOn ℝ ∞ h O :=
    (ψ.contMDiffOn_toFun.comp (hρ.mono inter_subset_left) (fun a ha ↦ ha.2)).contDiffOn
  obtain ⟨ε, hε, hball⟩ := exists_closedBall_subset_target C
  have hsymm : ContinuousOn ψ.toOpenPartialHomeomorph.symm (closedBall (0 : V) ε) :=
    ψ.toOpenPartialHomeomorph.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hball)
  let K₁ : Set M := ψ.toOpenPartialHomeomorph.symm '' closedBall (0 : V) ε
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).image_of_continuousOn hsymm
  let K' : Set A := i '' K₁
  have hK' : IsCompact K' := hK₁.image i.contMDiff.continuous
  have hball' : ∀ v ∈ closedBall (0 : V) ε, v ∈ ψ.target :=
    fun v hv ↦ hball (closedBall_subset_closedBall (by linarith) hv)
  have hK'O : K' ⊆ O := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨hrange (mem_range_self _), ?_⟩
    change ρ (i (ψ.toOpenPartialHomeomorph.symm v)) ∈ ψ.source
    rw [hρi]
    exact ψ.toOpenPartialHomeomorph.map_target (hball' v hv)
  have hsmall : ∀ p ∈ K', ‖h p‖ ≤ ε := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ‖ψ (ρ (i (ψ.toOpenPartialHomeomorph.symm v)))‖ ≤ ε
    rw [hρi]
    change ‖ψ.toOpenPartialHomeomorph (ψ.toOpenPartialHomeomorph.symm v)‖ ≤ ε
    rw [ψ.toOpenPartialHomeomorph.right_inv (hball' v hv)]
    exact mem_closedBall_zero_iff.mp hv
  obtain ⟨Cs, hCs0, hCs⟩ := exists_chartSpliceMap_bound ψ.open_target hO hg hh hK' hK'O hball hsmall
  have hmemK' : ∀ q : M, q ∈ ψ.source → ‖ψ q‖ < ε → i q ∈ K' := by
    intro q hq hq'
    refine ⟨q, ⟨ψ q, mem_closedBall_zero_iff.mpr hq'.le, ?_⟩, rfl⟩
    exact ψ.toOpenPartialHomeomorph.left_inv hq
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  have hdu : ∀ z ∈ Floer.closedStrip,
      DifferentiableWithinAt ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip z :=
    fun z hz ↦ (contDiffOn_straight_ambient C i u.map u.smooth).differentiableOn (by simp) z hz
  have hdw : ∀ z ∈ Floer.closedStrip,
      DifferentiableWithinAt ℝ (fun z ↦ i (C.straight w.map z)) Floer.closedStrip z :=
    fun z hz ↦ (contDiffOn_straight_ambient C i w.map w.smooth).differentiableOn (by simp) z hz
  have htr (R : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
      HasFDerivWithinAt (fun z' ↦ i (C.straight u.map (z' - (R, 0))))
        (fderivWithin ℝ (fun z ↦ i (C.straight u.map z)) Floer.closedStrip (z.1 + -R, z.2))
        Floer.closedStrip z := by
    have he : (fun z' : Point ↦ i (C.straight u.map (z' - (R, 0)))) =
        fun z' ↦ (fun z ↦ i (C.straight u.map z)) (z'.1 + -R, z'.2) := by
      funext z'
      rw [show z' - (R, 0) = (z'.1 + -R, z'.2) from Prod.ext (sub_eq_add_neg _ _) (sub_zero z'.2)]
    rw [he]
    exact hasFDerivWithinAt_translate (-R) (hdu _ hz)
  refine ⟨max (max Bu Bw) (Cs * (1 + max Bw 0 + max Bu 0)), ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveBand_small C w u hε] with R hR hB
  have hA := hR₀.at_length R hR
  let f : Point → A := fun z ↦ i (C.straight (positiveBreakingPreglue C w u R) z)
  have hstr (m : C(Square, M)) (z : Point) : C.straight m z = C.back z.2 (stripMap m z) := rfl
  have hF1 : ∀ z ∈ Floer.closedStrip, R / 2 + 1 ≤ z.1 →
      f z = i (C.straight u.map (z - (R, 0))) := by
    intro z hz h1
    change i (C.straight _ z) = _
    rw [hstr, hstr, hA.beyond z hz h1]
    simp
  have hF2 : ∀ z ∈ Floer.closedStrip, z.1 ≤ R / 2 - 1 → f z = i (C.straight w.map z) := by
    intro z hz h1
    change i (C.straight _ z) = _
    rw [hstr, hstr, hA.central z hz h1]
  let G := chartSpliceMap g h
  have hF3 : ∀ z ∈ Floer.closedStrip, |z.1 - R / 2| ≤ 2 →
      f z = G ((z.1 + -(R / 2), z.2), i (C.straight w.map z), i (C.straight u.map (z - (R, 0)))) := by
    intro z hz h2
    obtain ⟨hws, -, hus, -⟩ := hB z hz h2
    change _ = i (ψ.toOpenPartialHomeomorph.symm
      (β (z.1 + -(R / 2)) • ψ (ρ (i (C.straight w.map z))) +
        β (-(z.1 + -(R / 2))) • ψ (ρ (i (C.straight u.map (z - (R, 0)))))))
    rw [hρi, hρi, ← sub_eq_add_neg]
    by_cases hl : z.1 - R / 2 ≤ -1
    · rw [hF2 z hz (by linarith), TauCeti.Floer.pregluingCutoff_of_le_neg_one hl,
        TauCeti.Floer.pregluingCutoff_of_one_le (by linarith), one_smul, zero_smul, add_zero]
      change _ = i (ψ.toOpenPartialHomeomorph.symm (ψ.toOpenPartialHomeomorph _))
      rw [ψ.toOpenPartialHomeomorph.left_inv hws]
    by_cases hr : 1 ≤ z.1 - R / 2
    · rw [hF1 z hz (by linarith), TauCeti.Floer.pregluingCutoff_of_one_le hr,
        TauCeti.Floer.pregluingCutoff_of_le_neg_one (by linarith), one_smul, zero_smul, zero_add]
      change _ = i (ψ.toOpenPartialHomeomorph.symm (ψ.toOpenPartialHomeomorph _))
      rw [ψ.toOpenPartialHomeomorph.left_inv hus]
    have hwin : |z.1 - R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    change i (C.back z.2 (stripMap (positiveBreakingPreglue C w u R) z)) = _
    rw [hA.formula z hz]
    unfold ChordFlowCoordinates.positiveFormula
    rw [C.back_flow, C.positiveSplice_window w.map u.map hwin]
  intro z hz
  change ‖fderivWithin ℝ f Floer.closedStrip z‖ ≤ _
  by_cases hband : |z.1 - R / 2| < 3 / 2
  · have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦
        G ((z'.1 + -(R / 2), z'.2), i (C.straight w.map z'),
          i (C.straight u.map (z' - (R, 0)))) := by
      have hO' : IsOpen {z' : Point | |z'.1 - R / 2| < 3 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hband)]
        with z' hz' hz''
      exact hF3 z' hz' (le_of_lt (lt_of_lt_of_le hz'' (by norm_num)))
    rw [hev.fderivWithin_eq_of_mem hz]
    obtain ⟨hws, hwn, hus, hun⟩ := hB z hz (le_of_lt (lt_of_lt_of_le hband (by norm_num)))
    have hmem : ((z.1 + -(R / 2), z.2), i (C.straight w.map z),
        i (C.straight u.map (z - (R, 0)))) ∈ (Icc (-2 : ℝ) 2 ×ˢ Width) ×ˢ K' ×ˢ K' := by
      obtain ⟨b₁, b₂⟩ := abs_lt.mp hband
      exact ⟨⟨⟨by linarith, by linarith⟩, hz⟩, hmemK' _ hws hwn, hmemK' _ hus hun⟩
    obtain ⟨hGd, hGb⟩ := hCs _ hmem
    have hdtr : DifferentiableWithinAt ℝ (fun z' ↦ i (C.straight u.map (z' - (R, 0))))
        Floer.closedStrip z := (htr R hz).differentiableWithinAt
    have hb := norm_fderivWithin_chartSplice_le (G := G) (-(R / 2)) hz hGd (hdw z hz) hdtr
    rw [(htr R hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)] at hb
    have hz' : ((z.1 + -R, z.2) : Point) ∈ Floer.closedStrip := hz
    have e1 := (hu _ hz').trans (le_max_left Bu 0)
    have e2 := (hw z hz).trans (le_max_left Bw 0)
    refine hb.trans ((mul_le_mul hGb ?_ (by positivity) hCs0).trans (le_max_right _ _))
    linarith
  rcases lt_abs.mp (not_lt.mp hband |>.trans_lt' (by norm_num : (1 : ℝ) < 3 / 2)) with h1 | h1
  · -- right of the band: the fixed translate `û(· - R)`
    have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦ i (C.straight u.map (z' - (R, 0))) := by
      have hlt : R / 2 + 1 < z.1 := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt continuous_fst.continuousAt hlt)] with z' hz' hz''
      exact hF1 z' hz' hz''.le
    rw [hev.fderivWithin_eq_of_mem hz, (htr R hz).fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    have hz' : ((z.1 + -R, z.2) : Point) ∈ Floer.closedStrip := hz
    exact (hu _ hz').trans ((le_max_left _ _).trans (le_max_left _ _))
  · -- left of the band: the fixed `ŵ`
    have hev : f =ᶠ[𝓝[Floer.closedStrip] z] fun z' ↦ i (C.straight w.map z') := by
      have hlt : z.1 < R / 2 - 1 := by linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually_lt continuousAt_const hlt)] with z' hz' hz''
      exact hF2 z' hz' hz''.le
    rw [hev.fderivWithin_eq_of_mem hz]
    exact (hw z hz).trans ((le_max_right _ _).trans (le_max_left _ _))

end Positive

end JainFirst.Unconditional.ContinuationBreakingFrames
