module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue

/-!
# Physical convergence on the two outer regions of a trine splice

The original component tubes have continuous compactifications. Their
continuity gives a displacement modulus uniform over the entire closed
strip, including its ends. The literal exterior formulas for the spliced
tube therefore turn a uniform bound on the completed coordinate value
into uniform physical closeness to the two original translated strips.
No regularity or convergence of the corrected maps is assumed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "PairFeatures" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Compactification makes the displacement modulus independent of the
longitudinal position, including both limiting chords. -/
theorem trineSpatialTube_exists_uniform_fibre_displacement
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := P) δ planes) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (q : Square) (x : Fibre), ‖x‖ < η →
      dist (S.compactTube (q,x)) (S.compactTube (q,0)) < ε := by
  have hr : 0 < S.radius / 2 := half_pos S.radius_pos
  have hK : IsCompact ((univ : Set Square) ×ˢ closedBall (0 : Fibre) (S.radius / 2)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hCont : ContinuousOn S.compactTube
      ((univ : Set Square) ×ˢ closedBall (0 : Fibre) (S.radius / 2)) :=
    S.compactTube_continuous.mono (by
      intro q hq
      refine ⟨mem_univ _, ?_⟩
      exact (mem_closedBall.1 hq.2).trans_lt (by linarith [S.radius_pos]))
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨min (S.radius / 2) η, lt_min hr hη, ?_⟩
  intro q x hx
  have hxK : (q,x) ∈ (univ : Set Square) ×ˢ closedBall (0 : Fibre) (S.radius / 2) :=
    ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using
      (lt_of_lt_of_le hx (min_le_left _ _)).le⟩
  have hzeroK : (q,(0 : Fibre)) ∈
      (univ : Set Square) ×ˢ closedBall (0 : Fibre) (S.radius / 2) :=
    ⟨mem_univ _, mem_closedBall_self hr.le⟩
  apply hUniform _ hxK _ hzeroK
  simpa only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg x)] using
    lt_of_lt_of_le hx (min_le_right _ _)

/-- The two fixed alignment maps preserve a uniform displacement modulus. -/
theorem trineSpatialTube_exists_uniform_aligned_displacement
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := P) δ planes) (e : Fibre ≃L[ℝ] Fibre)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (q : Square) (x : Fibre), ‖x‖ < η →
      dist (S.compactTube (q,e x)) (S.compactTube (q,0)) < ε := by
  obtain ⟨η,hη,hDisplacement⟩ := trineSpatialTube_exists_uniform_fibre_displacement S hε
  have he : 0 < ‖e.toContinuousLinearMap‖ + 1 := by positivity
  refine ⟨η / (‖e.toContinuousLinearMap‖ + 1), div_pos hη he, ?_⟩
  intro q x hx
  apply hDisplacement q (e x)
  calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ (‖e.toContinuousLinearMap‖ + 1) * ‖x‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
    _ < η := by nlinarith [(lt_div_iff₀ he).1 hx]

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)} {δ : ℝ}
  (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre) (eL eR : Fibre ≃L[ℝ] Fibre)
  (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
  (A : TrineGluingWholeCoefficientData L R ψ eL eR N)
  (r : ℝ) (W : Set PairFeatures) (rChart : ℝ)

local notation "Packet" ℓ => TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ
local notation "Source" ℓ => StripW1p δ
  (chordSplicedPlanes D hσ ψ L.tube R.tube eL eR B ℓ) 4

variable {L R ψ B eL eR N A r W rChart}

/-- A completed state has the literal original left component tube on
the entire left exterior of the splice. -/
theorem TrineGluingNonlinearTubeData.corrected_left_eq
    {ℓ : ℝ} (C : Packet ℓ) (b : Source ℓ) (hb : b ∈ C.tube.region)
    {z : Point} (hz : z ∈ Floer.closedStrip) (hs : z.1 ≤ -1) :
    stripMap (C.tube.map b) z =
      L.tube.tube (z + (ℓ,0), eL (C.tube.fullBoundedValue b z)) := by
  rw [C.tube.stripMap_eq_tube hb hz, C.literal ⟨hz,mem_univ _⟩,
    chordFlowSplicedTube_left D hσ ψ L.tube R.tube eL eR ℓ _ hs,
    C.tube.fullBoundedValue_apply]
  rw [show closedStripValuePoint z = ⟨z,hz⟩ from
    Subtype.ext (closedStripValuePoint_coe (z := z) hz)]

/-- The same completed state has the original right component tube on
the entire right exterior of the splice. -/
theorem TrineGluingNonlinearTubeData.corrected_right_eq
    {ℓ : ℝ} (C : Packet ℓ) (b : Source ℓ) (hb : b ∈ C.tube.region)
    {z : Point} (hz : z ∈ Floer.closedStrip) (hs : 1 ≤ z.1) :
    stripMap (C.tube.map b) z =
      R.tube.tube (z - (ℓ,0), eR (C.tube.fullBoundedValue b z)) := by
  rw [C.tube.stripMap_eq_tube hb hz, C.literal ⟨hz,mem_univ _⟩,
    chordFlowSplicedTube_right D hσ ψ L.tube R.tube eL eR ℓ _ hs,
    C.tube.fullBoundedValue_apply]
  rw [show closedStripValuePoint z = ⟨z,hz⟩ from
    Subtype.ext (closedStripValuePoint_coe (z := z) hz)]

variable (L R ψ B eL eR N A r W rChart)

/-- A small completed coordinate value forces uniform physical
closeness to the original translated components on both full exteriors.
The modulus is independent of the neck length and of the tube packet. -/
theorem exists_trineSpatialSplice_uniform_outer_displacement
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (ℓ : ℝ) (C : Packet ℓ) (b : Source ℓ), b ∈ C.tube.region →
      (∀ z : Point, ‖C.tube.fullBoundedValue b z‖ < η) →
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap (C.tube.map b) z) (stripMap u.map (z + (ℓ,0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap (C.tube.map b) z) (stripMap v.map (z - (ℓ,0))) < ε) := by
  obtain ⟨ηL,hηL,hLeft⟩ := trineSpatialTube_exists_uniform_aligned_displacement L.tube eL hε
  obtain ⟨ηR,hηR,hRight⟩ := trineSpatialTube_exists_uniform_aligned_displacement R.tube eR hε
  refine ⟨min ηL ηR, lt_min hηL hηR, ?_⟩
  intro ℓ C b hb hValue
  constructor
  · intro z hz hs
    rw [C.corrected_left_eq b hb hz hs]
    let q : Square := (stripParameter (z + (ℓ,0)).1,chordParameter (z + (ℓ,0)).2)
    have hBase : stripMap u.map (z + (ℓ,0)) =
        L.tube.compactTube (q,0) :=
      (congrArg (fun f : C(Square,P) ↦ stripMap f (z + (ℓ,0))) L.map_zero).symm.trans
        (L.tube.map_zero q)
    have hPhysical := L.tube.compactTube_pullback
      (z + (ℓ,0)) (eL (C.tube.fullBoundedValue b z))
    rw [hBase, ← hPhysical]
    exact hLeft q (C.tube.fullBoundedValue b z) ((hValue z).trans_le (min_le_left _ _))
  · intro z hz hs
    rw [C.corrected_right_eq b hb hz hs]
    let q : Square := (stripParameter (z - (ℓ,0)).1,chordParameter (z - (ℓ,0)).2)
    have hBase : stripMap v.map (z - (ℓ,0)) =
        R.tube.compactTube (q,0) :=
      (congrArg (fun f : C(Square,P) ↦ stripMap f (z - (ℓ,0))) R.map_zero).symm.trans
        (R.tube.map_zero q)
    have hPhysical := R.tube.compactTube_pullback
      (z - (ℓ,0)) (eR (C.tube.fullBoundedValue b z))
    rw [hBase, ← hPhysical]
    exact hRight q (C.tube.fullBoundedValue b z) ((hValue z).trans_le (min_le_right _ _))

end JainFirst.Pairwise.TrineAmbient
