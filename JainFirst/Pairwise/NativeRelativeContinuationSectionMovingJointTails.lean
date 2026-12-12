module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving

/-!
# Coverage estimates with a moving lower boundary

After straightening to the zero-neck tube both full chords are unchanged.
The pullback is literally the identity on the tails, locally in the
longitudinal variable. The two strips may have different necks and rates.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {forward : Bool}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))} {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {K : ContinuationData form}
  {input output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))} {T₀ : ℝ}
  {u : ContinuationStrip K
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
    (fun _ ↦ range j₁) input output} {δ : ℝ}


theorem pullback_on_tails (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (T : ℝ) (v : C(Square, Target)) {z : Point} (hz : |T| + 2 ≤ |z.1|) :
    stripMap (sectionGaugePhysicalMap W forward T 0 v) z = stripMap v z := by
  change sectionGaugeMotion W forward T 0 (stripParameter z.1, chordParameter z.2)
    (stripMap v z) = _
  rw [sectionGaugeMotion, (referenceClock_common_tails forward T
    (mem_sourceTails_of_le_abs hz) (chordParameter z.2)).1, planarGaugeMotion_zero]

omit [FiniteDimensional ℝ B₁] [I₁.Boundaryless] [IsManifold I₁ ∞ N₁] in
/-- The comparison is made after the two different inverse gauges. A
common large cutoff suffices, without a common rate assumption. -/
theorem reference_difference_decay
    {K' : ContinuationData form} {T : ℝ}
    (v : ContinuationStrip K'
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward T c) K₀)
      (fun _ ↦ range j₁) input output)
    (hu : ContinuationStripFullEndJets u δ) (hv : ContinuationStripFullEndJets v δ)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc (0 : ℝ) 1)) :
    let b : Point → Ambient := fun z ↦
      incl (stripMap (sectionGaugePhysicalMap W forward T 0 v.map) z) -
        incl (stripMap (sectionGaugePhysicalMap W forward T₀ 0 u.map) z)
    ∃ rate > δ, ∃ B R₀ : ℝ, ∀ z ∈ Floer.closedStrip, R₀ ≤ |z.1| →
      ‖b z‖ + ‖fderivWithin ℝ b Floer.closedStrip z‖ ≤ B * Real.exp (-(rate * |z.1|)) := by
  intro b
  let a : Point → Ambient := fun z ↦ incl (stripMap v.map z) - incl (stripMap u.map z)
  obtain ⟨rate,hr,B,R₀,_,_,h⟩ :=
    exists_sameChordContinuation_ambient_firstJetDecay u v hu hv hIn hOut incl (incl).contMDiff
  let cutoff := max (|T| + 2) (|T₀| + 2)
  refine ⟨rate,hr,B,max R₀ (cutoff + 1),fun z hz hlarge ↦ ?_⟩
  have hc : cutoff < |z.1| := lt_of_lt_of_le (lt_add_one cutoff) (le_of_max_le_right hlarge)
  have he : b =ᶠ[𝓝[Floer.closedStrip] z] a := by
    have ho : IsOpen {w : Point | cutoff < |w.1|} :=
      isOpen_lt continuous_const continuous_fst.abs
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hc)] with w hw
    have hw' : cutoff ≤ |w.1| := (show cutoff < |w.1| from hw).le
    dsimp only [b,a]
    rw [pullback_on_tails W forward T v.map (le_of_max_le_left hw'),
      pullback_on_tails W forward T₀ u.map (le_of_max_le_right hw')]
  rw [he.fderivWithin_eq_of_mem hz, show b z = a z from mem_of_mem_nhdsWithin hz he]
  exact h z hz (le_of_max_le_left hlarge)

/-- Take a single open neighbourhood in parameters and compactified
maps before recovering any candidate's weighted coordinates. -/
theorem exists_pullback_neighbourhood (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (p₀ : ℝ × (HilbertParameters × HilbertParameters))
    (v : C(Square, Target)) {η : ℝ} (hη : 0 < η) :
    ∃ O : Set ((ℝ × (HilbertParameters × HilbertParameters)) × C(Square, Target)),
      IsOpen O ∧ (p₀,v) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood p₀.1) ∧
      ∀ p w, (p,w) ∈ O → ∀ z : Point,
        ‖incl (stripMap (sectionGaugePhysicalMap W forward p.1 0 w) z) -
          incl (stripMap (sectionGaugePhysicalMap W forward p₀.1 0 v) z)‖ ≤ η := by
  let X := (ℝ × (HilbertParameters × HilbertParameters)) × C(Square, Target)
  let i : C(Target, Ambient) := ⟨incl,(incl).contMDiff.continuous⟩
  let ambient := fun p : X ↦ i.comp (sectionGaugePhysicalMap W forward p.1.1 0 p.2)
  have ht : Continuous (fun p : X ↦ (p.1.1,(0 : ℝ))) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_const
  have hp := (continuous_sectionGaugePhysicalMap_joint (D := D) W forward).comp
    (ht.prodMk continuous_snd)
  have hA : Continuous ambient := (ContinuousMap.continuous_postcomp i).comp hp
  let center := ambient (p₀,v)
  let O : Set X := {p | p.1 ∈ movingNeckNeighborhood p₀.1 ∧ ‖ambient p - center‖ < η}
  have hN : IsOpen {p : X | p.1 ∈ movingNeckNeighborhood p₀.1} := by
    change IsOpen {p : X | p.1.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)}
    exact isOpen_Ioo.preimage continuous_fst.fst
  have hO : IsOpen O :=
    hN.inter (isOpen_lt (hA.sub continuous_const).norm continuous_const)
  have h0 : (p₀,v) ∈ O := by
    refine ⟨mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀),?_⟩
    change ‖center - center‖ < η
    simpa only [sub_self,norm_zero] using hη
  refine ⟨O,hO,h0,fun _ h ↦ h.1,?_⟩
  intro p w h z
  change ‖(ambient (p,w) - center) (stripParameter z.1,chordParameter z.2)‖ ≤ η
  exact ((ambient (p,w) - center).norm_coe_le_norm _).trans h.2.le

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
