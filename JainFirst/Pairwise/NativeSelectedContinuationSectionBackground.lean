module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.StripDomain

/-! Compact weighted feature closure of the actual continuation chart.
Only a positive spatial radius is reduced, after the compact readout is fixed.
The equation, continuation parameter, original chords and weight are unchanged. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {X E A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Jet" => (X × (Point →L[ℝ] X))
local instance : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace (Point →L[ℝ] X) := FiniteDimensional.proper ℝ (Point →L[ℝ] X)

private theorem uniqueDiffOn_closedStrip_feature : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    Set.ext (fun z ↦ by simp [closedStrip])
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

/-- Boundedness is of the literal whole first jet of the fixed compact
feature map, including the derivative of the full physical gauge. -/
theorem exists_nativeContinuationJetBackground (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) closedStrip) {B : ℝ}
    (hB : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap f) closedStrip z‖ ≤ B) :
    ∃ b : Point →ᵇ Jet, IsCompact (closure (range b)) ∧
      (∀ z ∈ closedStrip, b z = (stripMap f z, fderivWithin ℝ (stripMap f) closedStrip z)) ∧
      (∀ x ∈ closure (range b), x.1 ∈ range f) := by
  let cap (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))
  have hcap : Continuous cap :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hcapm (z : Point) : cap z ∈ closedStrip := (chordParameter z.2).property
  have hcap_eq {z : Point} (hz : z ∈ closedStrip) : cap z = z :=
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  let J (z : Point) : Jet := (stripMap f z, fderivWithin ℝ (stripMap f) closedStrip z)
  have hJ : ContDiffOn ℝ ∞ J closedStrip := hf.prodMk
    (hf.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_feature (by simp))
  let c : C(Point, Jet) := ⟨J ∘ cap, hJ.continuousOn.comp_continuous hcap hcapm⟩
  let K : Set Jet := range f ×ˢ closedBall (0 : Point →L[ℝ] X) B
  have hK : IsCompact K := (isCompact_range f.continuous).prod (isCompact_closedBall _ _)
  have hcK (z : Point) : c z ∈ K := by
    refine ⟨mem_range_self (stripParameter (cap z).1, chordParameter (cap z).2), ?_⟩
    change dist (c z).2 0 ≤ B
    rw [dist_zero_right]
    exact hB (cap z) (hcapm z)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let b : Point →ᵇ Jet := BoundedContinuousFunction.ofNormedAddCommGroup c c.continuous C
    (fun z ↦ hC (c z) (hcK z))
  have hClosed : closure (range b) ⊆ K :=
    closure_minimal (by rintro _ ⟨z, rfl⟩; exact hcK z) hK.isClosed
  refine ⟨b, hK.of_isClosed_subset isClosed_closure hClosed, ?_, fun _ hx ↦ (hClosed hx).1⟩
  intro z hz
  change J (cap z) = J z
  rw [hcap_eq hz]

/-- Every input here is produced from one literal compact tube: its exact
value and injective vertical derivative on the entire center image. The
positive radius chosen here works for all feature jets and all Hilbert
parameters without changing the state weight. -/
theorem exists_nativeContinuationCoefficientRadius
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) closedStrip)
    {B : ℝ} (hB : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap f) closedStrip z‖ ≤ B)
    (readout : X × E → A) (hr : ContDiff ℝ ∞ readout) {O : Set A}
    (hO : IsOpen O) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hCenter : ∀ q : Square, Injective (vertical readout (f q, 0)) ∧ readout (f q, 0) ∈ O) :
    ∃ (b : Point →ᵇ Jet) (U : Set Jet) (r : ℝ), IsOpen U ∧ 0 < r ∧ r ≤ r₀ ∧
      (∀ z ∈ closedStrip, b z = (stripMap f z, fderivWithin ℝ (stripMap f) closedStrip z)) ∧
      b ∈ boundedCompositionDomain U ∧ U ×ˢ ball (0 : E) r ⊆ domain readout O := by
  obtain ⟨b, hbK, hb, hbVal⟩ := exists_nativeContinuationJetBackground f hf hB
  have hDom : ∀ x ∈ closure (range b), (x, (0 : E)) ∈ domain readout O := by
    intro x hx
    obtain ⟨q, hq⟩ := hbVal x hx
    change Injective (vertical readout (x.1, 0)) ∧ readout (x.1, 0) ∈ O
    rw [← hq]
    exact hCenter q
  -- The compact-range tube lemma only uses the types of its two factors.
  have hZ : closure (range b) ×ˢ ({0} : Set E) ⊆ domain readout O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy' : y = 0 := Set.mem_singleton_iff.mp hy
    exact hy'.symm ▸ hDom x hx
  obtain ⟨U, V, hU, hV, hu, hv, hProd⟩ :=
    generalized_tube_lemma hbK isCompact_singleton (isOpen_domain readout hr hO) hZ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton _)))
  refine ⟨b, U, min r r₀, hU, lt_min hr hr₀, min_le_right _ _, hb, hu, ?_⟩
  exact fun _ hx ↦ hProd ⟨hx.1, hball (ball_subset_ball (min_le_left _ _) hx.2)⟩

end JainFirst.Pairwise.NativeSelectedContinuationSection
