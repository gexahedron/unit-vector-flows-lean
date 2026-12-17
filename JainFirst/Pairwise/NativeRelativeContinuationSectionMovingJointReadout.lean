module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout

/-!
# Reading the moving section in the supplied fixed tube

The physical inverse first returns to the fixed lower brane at neck zero.
It then reads bounded values using the retained compact tube. Both maps
vary continuously with the whole compactified strip and the parameters.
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
set_option maxHeartbeats 1800000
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

namespace MovingReferenceReadout

variable (C : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ u δ)

local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "State" => StripW1p δ C.planes 4
local notation "S" t:max => relativeMovingTube W forward C.tube T₀ t

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- The two successive motions reduce to a single change from the raw tube. -/
theorem physicalMap_from_raw (T : ℝ) (x : State) :
    (S T).map x = sectionGaugePhysicalMap W forward 0 T (C.rawTube.map x) := by
  rw [C.tube_eq_relative_raw,relativeMovingTube_map,relativeMovingTube_map,
    sectionGaugePhysicalMap_comp]

/-- Joint continuity, with no restriction on the finite neck. -/
theorem physicalMap_continuousOn (Q : Set Parameter) :
    ContinuousOn (fun x : State × Parameter ↦
      (x.2,(S x.2.1).map x.1)) (C.tube.region ×ˢ Q) := by
  let Rg := C.tube.region ×ˢ Q
  have hc : ContinuousOn (C.tube.map ∘ (Prod.fst : State × Parameter → State)) Rg :=
    C.tube.continuousOn_map.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have ht : Continuous (fun x : State × Parameter ↦ (T₀,x.2.1)) :=
    (continuous_const (y := T₀)).prodMk (continuous_fst.comp continuous_snd)
  have hp := (continuous_sectionGaugePhysicalMap_joint (D := D) W forward).comp_continuousOn
    (ht.continuousOn.prodMk hc)
  have h := (continuous_snd (X := State) (Y := Parameter)).continuousOn.prodMk hp
  refine h.congr ?_
  intro x _
  exact Prod.ext rfl (relativeMovingTube_map W forward C.tube T₀ x.2.1 x.1)

/-- A single continuous bounded-value inverse for all nearby parameters. -/
theorem exists_joint_readout (c : HilbertParameters × HilbertParameters) :
    ∃ (r : ℝ) (O : Set (Parameter × C(Square, Target))),
      0 < r ∧ IsOpen O ∧ ((T₀,c),u.map) ∈ O ∧
      ∃ read : O → (Point →ᵇ Fibre), Continuous read ∧
        ∀ (p : Parameter) x, x ∈ C.tube.region →
          ‖C.tube.fullBoundedValue x‖ < r →
          ∀ hx : (p,(S p.1).map x) ∈ O,
            read ⟨(p,(S p.1).map x),hx⟩ = C.tube.fullBoundedValue x := by
  obtain ⟨r,U,hr,hU,hCenter,read,hCont,hRead⟩ :=
    C.referenceCompactTube.exists_continuation_continuous_valueReadout
      C.rawTube C.raw_compactTube
  let pull := fun p : Parameter × C(Square, Target) ↦
    sectionGaugePhysicalMap W forward p.1.1 0 p.2
  have ht : Continuous (fun x : Parameter × C(Square, Target) ↦ (x.1.1,(0 : ℝ))) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_const
  have hc : Continuous pull := (continuous_sectionGaugePhysicalMap_joint (D := D) W forward).comp
    (ht.prodMk continuous_snd)
  let a : (pull ⁻¹' U) → U := fun p ↦ ⟨pull p.val,p.property⟩
  have ha : Continuous a := (hc.comp continuous_subtype_val).subtype_mk _
  refine ⟨r,pull ⁻¹' U,hr,hU.preimage hc,hCenter,read ∘ a,hCont.comp ha,?_⟩
  intro p x hx hv hm
  have hMap : pull (p,(S p.1).map x) = C.rawTube.map x := by
    change sectionGaugePhysicalMap W forward p.1 0 ((S p.1).map x) = _
    rw [C.physicalMap_from_raw,sectionGaugePhysicalMap_inverse]
  have hmem : C.rawTube.map x ∈ U := hMap ▸ (show pull (p,(S p.1).map x) ∈ U from hm)
  have he : a ⟨(p,(S p.1).map x),hm⟩ = ⟨C.rawTube.map x,hmem⟩ := Subtype.ext hMap
  rw [Function.comp_apply,he]
  rw [C.tube_eq_relative_raw] at hx hv ⊢
  exact hRead x hx hv hmem

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
