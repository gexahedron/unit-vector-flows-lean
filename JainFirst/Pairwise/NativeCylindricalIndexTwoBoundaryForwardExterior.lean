module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice

/-! Compactified component displacement for the actual noncompact
cylindrical corrected family. Only compactness of the square and of
finite-dimensional closed balls is used. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance forwardExteriorFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local instance forwardExteriorFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E

local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ,E) M E ∞

/-- Compactification makes the displacement modulus independent of the
longitudinal position, including both limiting chords. -/
theorem cylindrical_uniform_fibre_displacement
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (q : Square) (x : E), ‖x‖ < η →
      dist (S.compactTube (q,x)) (S.compactTube (q,0)) < ε := by
  have hr : 0 < S.radius / 2 := half_pos S.radius_pos
  have hK : IsCompact ((univ : Set Square) ×ˢ closedBall (0 : E) (S.radius / 2)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hCont : ContinuousOn S.compactTube
      ((univ : Set Square) ×ˢ closedBall (0 : E) (S.radius / 2)) :=
    S.compactTube_continuous.mono (by
      intro q hq
      refine ⟨mem_univ _, ?_⟩
      exact (mem_closedBall.1 hq.2).trans_lt (by linarith [S.radius_pos]))
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨min (S.radius / 2) η, lt_min hr hη, ?_⟩
  intro q x hx
  have hxK : (q,x) ∈ (univ : Set Square) ×ˢ closedBall (0 : E) (S.radius / 2) :=
    ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using
      (lt_of_lt_of_le hx (min_le_left _ _)).le⟩
  have hzeroK : (q,(0 : E)) ∈
      (univ : Set Square) ×ˢ closedBall (0 : E) (S.radius / 2) :=
    ⟨mem_univ _, mem_closedBall_self hr.le⟩
  apply hUniform _ hxK _ hzeroK
  simpa only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg x)] using
    lt_of_lt_of_le hx (min_le_right _ _)

/-- The two fixed alignment maps preserve a uniform displacement modulus. -/
theorem cylindrical_uniform_aligned_displacement
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (e : E ≃L[ℝ] E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (q : Square) (x : E), ‖x‖ < η →
      dist (S.compactTube (q,e x)) (S.compactTube (q,0)) < ε := by
  obtain ⟨η,hη,hDisplacement⟩ := cylindrical_uniform_fibre_displacement S hε
  have he : 0 < ‖e.toContinuousLinearMap‖ + 1 := by positivity
  refine ⟨η / (‖e.toContinuousLinearMap‖ + 1), div_pos hη he, ?_⟩
  intro q x hx
  apply hDisplacement q (e x)
  calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ (‖e.toContinuousLinearMap‖ + 1) * ‖x‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
    _ < η := by nlinarith [(lt_div_iff₀ he).1 hx]

/-- The literal spatial tube recovers the unclamped physical point on the
closed strip. This is the existing coordinate readout, using only the two
public spatial value equations. -/
private theorem cylindrical_stripMap_eq_tube_fullBoundedValue
    {B : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ B) {b : StripW1p δ B 4}
    (hb : b ∈ S.region) {w : Point} (hw : w ∈ closedStrip) :
    stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w) := by
  rw [S.stripMap_eq_tube hb hw, S.fullBoundedValue_apply]
  exact congrArg (fun z : ClosedStripDomain ↦ S.tube (w, S.value b z))
    (Subtype.ext (closedStripValuePoint_coe hw)).symm

/-- The same original aligned component tubes govern both full physical
exteriors uniformly in the length. This uses the literal direct splice
and exact centre equations, not a renormalized weight or glued chart. -/
theorem cylindrical_uniform_correctedExterior
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (u v : C(Square,M))
    (hS : ∀ q : Square, S.compactTube (q,0) = u q)
    (hT : ∀ q : Square, T.compactTube (q,0) = v q)
    (ψ : Chart) (eL eR : E ≃L[ℝ] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (ℓ : ℝ) {B : Bool → ℝ → Submodule ℝ E}
      (U : SpatialStripTube I (M := M) δ B) (x : StripW1p δ B 4), x ∈ U.region →
      U.tube = DirectSplice.tube ψ S T eL eR ℓ →
      ‖U.fullBoundedValue x‖ < η →
      (∀ z ∈ closedStrip, z.1 ≤ -1 →
        dist (stripMap (U.map x) z) (stripMap u (z+(ℓ,0))) < ε) ∧
      (∀ z ∈ closedStrip, 1 ≤ z.1 →
        dist (stripMap (U.map x) z) (stripMap v (z-(ℓ,0))) < ε) := by
  obtain ⟨ηL,hηL,hL⟩ := cylindrical_uniform_aligned_displacement S eL hε
  obtain ⟨ηR,hηR,hR⟩ := cylindrical_uniform_aligned_displacement T eR hε
  refine ⟨min ηL ηR,lt_min hηL hηR,?_⟩
  intro ℓ B U x hx hTube hSmall
  have hAt (z : Point) : ‖U.fullBoundedValue x z‖ < min ηL ηR :=
    (BoundedContinuousFunction.norm_coe_le_norm (U.fullBoundedValue x) z).trans_lt hSmall
  constructor
  · intro z hz hSide
    rw [cylindrical_stripMap_eq_tube_fullBoundedValue U hx hz,hTube,DirectSplice.tube_left ψ S T eL eR ℓ _ hSide,
      ← S.compactTube_pullback,show stripMap u (z+(ℓ,0)) = u
        (stripParameter (z+(ℓ,0)).1,chordParameter (z+(ℓ,0)).2) from rfl,← hS]
    exact hL _ _ ((hAt z).trans_le (min_le_left _ _))
  · intro z hz hSide
    rw [cylindrical_stripMap_eq_tube_fullBoundedValue U hx hz,hTube,DirectSplice.tube_right ψ S T eL eR ℓ _ hSide,
      ← T.compactTube_pullback,show stripMap v (z-(ℓ,0)) = v
        (stripParameter (z-(ℓ,0)).1,chordParameter (z-(ℓ,0)).2) from rfl,← hT]
    exact hR _ _ ((hAt z).trans_le (min_le_right _ _))

/-- The actual two forward translates converge on every compact
closed-strip body, including all boundary points. The corrections may
live in different weighted source spaces for every neck length. -/
theorem cylindrical_correctedExterior_tendsto_shifted
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (u v : C(Square,M))
    (hS : ∀ q : Square, S.compactTube (q,0) = u q)
    (hT : ∀ q : Square, T.compactTube (q,0) = v q)
    (ψ : Chart) (eL eR : E ≃L[ℝ] E) {ι : Type} {p : Filter ι}
    (ℓ : ι → ℝ) (hℓ : Tendsto ℓ p atTop) (B : ι → Bool → ℝ → Submodule ℝ E)
    (U : ∀ i, SpatialStripTube I (M := M) δ (B i)) (x : ∀ i, StripW1p δ (B i) 4)
    (hPacket : ∀ᶠ i in p, x i ∈ (U i).region ∧ (U i).tube = DirectSplice.tube ψ S T eL eR (ℓ i))
    (hSmall : Tendsto (fun i ↦ ‖(U i).fullBoundedValue (x i)‖) p (𝓝 0))
    {K : Set Point} (hK : IsCompact K) (hStrip : K ⊆ closedStrip) :
    TendstoUniformlyOn (fun i z ↦ stripMap ((U i).map (x i)) (z+(-ℓ i,0))) (stripMap u) p K ∧
    TendstoUniformlyOn (fun i z ↦ stripMap ((U i).map (x i)) (z+(ℓ i,0))) (stripMap v) p K := by
  obtain ⟨a,ha⟩ := hK.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) K from continuous_fst.abs.continuousOn)
  have hBound (z : Point) (hz : z ∈ K) : -a ≤ z.1 ∧ z.1 ≤ a :=
    abs_le.mp (ha (mem_image_of_mem _ hz))
  have hLong : ∀ᶠ i in p, a + 1 ≤ ℓ i := hℓ.eventually (eventually_ge_atTop _)
  have hOuter (ε : ℝ) (hε : 0 < ε) := cylindrical_uniform_correctedExterior S T u v hS hT ψ eL eR hε
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    obtain ⟨η,hη,hMod⟩ := hOuter ε hε
    have hs := hSmall.eventually (gt_mem_nhds hη)
    filter_upwards [hPacket,hs,hLong] with i hi hxi hri
    intro z hz
    have hZ : z + (-ℓ i,0) ∈ closedStrip := by simpa [closedStrip] using hStrip hz
    have hZs : (z + (-ℓ i,0)).1 ≤ -1 := by
      change z.1 + -ℓ i ≤ -1
      linarith [(hBound z hz).2]
    have hCancel : z + (-ℓ i,0) + (ℓ i,0) = z := by
      ext <;> simp [add_assoc]
    simpa only [hCancel,dist_comm] using (hMod (ℓ i) (U i) (x i) hi.1 hi.2 hxi).1 _ hZ hZs
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    obtain ⟨η,hη,hMod⟩ := hOuter ε hε
    have hs := hSmall.eventually (gt_mem_nhds hη)
    filter_upwards [hPacket,hs,hLong] with i hi hxi hri
    intro z hz
    have hZ : z + (ℓ i,0) ∈ closedStrip := by simpa [closedStrip] using hStrip hz
    have hZs : 1 ≤ (z + (ℓ i,0)).1 := by
      change 1 ≤ z.1 + ℓ i
      linarith [(hBound z hz).1]
    have hCancel : z + (ℓ i,0) - (ℓ i,0) = z := add_sub_cancel_right _ _
    simpa only [hCancel,dist_comm] using (hMod (ℓ i) (U i) (x i) hi.1 hi.2 hxi).2 _ hZ hZs

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedExterior_tendsto_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedExterior_tendsto_shifted
