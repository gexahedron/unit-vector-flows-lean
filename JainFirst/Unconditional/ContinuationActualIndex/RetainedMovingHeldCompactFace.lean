module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenPrincipalComputed
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenFeatureDomain
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Read the retained moving comparison's exact compact face after the
original shear, in the physical stationary chord-start frame. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis GraphTrace NativeInterface.V2
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

/-- The actual original strip datum at the actual stationary chord
in the retained physical chord-start frame. -/
def retainedMovingHeldStationaryStructure
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (A : StripData ωE) (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (t : ℝ) : AlmostComplexStructure Fibre :=
  let x := u (face d,chordStart)
  let e₀ := retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart)
  ((ContinuationData.ofStripData A).targetStructure (0,t) x).transport e₀.symm.toLinearEquiv

private theorem retainedMovingHeldStripData_structure_clock
    (A : StripData ωE) (s t : ℝ) (x : Target) :
    (ContinuationData.ofStripData A).targetStructure (s,t) x =
      (ContinuationData.ofStripData A).targetStructure (0,t) x := by
  apply AlmostComplexStructure.toLinearMap_injective
  apply LinearMap.ext
  intro w
  simp only [ContinuationData.targetStructure_apply, ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp, ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- The literal compact face in the exact physical chart is the native
stationary end structure after normalization by the original shear.
There is no separate stationary spectral structure to choose. -/
theorem retainedMovingHeldCompactFace_normalized_eq_stationary
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (A : StripData ωE) (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (hStationary : ∀ t, u (face d,t) = u (face d,chordStart))
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (J : C(Square,AlmostComplexStructure Fibre)) :
    let v := planarGaugePullbackCenter W forward u
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix)
    let x := u (face d,chordStart)
    let κ := movingBoundaryClock forward (face d)
    let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
    let vₚ : C(Square,ℂ) := ⟨fun a ↦ (v a).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun a ↦ (v a).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    (∀ a, J a = ((ContinuationData.ofStripData A).targetStructure (χ a).1 (u a)).transport
      (retainedMovingPhysicalVerticalFrame W forward u F a).symm.toLinearEquiv) →
    ∀ t ∈ Width, (J (face d,chordParameter t)).transport
      (continuationIndexFibreShearEquiv ((chordParameter t : ℝ)*gain)).symm.toLinearEquiv =
        retainedMovingHeldStationaryStructure W forward d A u F t := by
  intro v χ x κ gain vₚ v₀ v₁ vD T₀ T₁ Td hCert hFrame hGeom t ht
  let τ : ChordInterval := chordParameter t
  let q : Square := (face d,τ)
  let s₀ : ℝ := if d then 2 else -2
  let e₀ := retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart)
  let e : Fibre ≃L[ℝ] Fibre := continuationIndexFibreShearEquiv ((τ : ℝ)*gain)
  let J₀ : AlmostComplexStructure Fibre :=
    ((ContinuationData.ofStripData A).targetStructure (s₀,(τ : ℝ)) x).transport e₀.symm.toLinearEquiv
  have hτ : (τ : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hClock : (χ q).1 = (s₀,(τ : ℝ)) := by
    change (c (face d),(τ : ℝ)) = _
    rw [actualMovingCompactClock_face d c hc]
  have he (w : Fibre) : e w = continuationIndexFibreShear ((τ : ℝ)*gain) w := rfl
  have hInter (w : Fibre) : J q (e w) = e (J₀ w) := by
    rw [hGeom q,hClock,he w,he (J₀ w)]
    exact retainedMovingPhysicalPrincipal_comp_shear_of_exactMatrix W forward d u F
      (ContinuationData.ofStripData A) s₀ hStationary τ w T₀ T₁ Td hCert hFrame
  have hEnd : J₀ = retainedMovingHeldStationaryStructure W forward d A u F t := by
    change ((ContinuationData.ofStripData A).targetStructure (s₀,(τ : ℝ)) x).transport
        e₀.symm.toLinearEquiv =
      ((ContinuationData.ofStripData A).targetStructure (0,t) x).transport e₀.symm.toLinearEquiv
    rw [hτ,retainedMovingHeldStripData_structure_clock A s₀ t x]
  apply AlmostComplexStructure.toLinearMap_injective
  apply LinearMap.ext
  intro w
  change ((J q).transport e.symm.toLinearEquiv) w = retainedMovingHeldStationaryStructure W forward d A u F t w
  rw [AlmostComplexStructure.transport_apply]
  change e.symm (J q (e w)) = _
  rw [hInter,e.symm_apply_apply,hEnd]

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingHeldCompactFace_normalized_eq_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingHeldCompactFace_normalized_eq_stationary

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
