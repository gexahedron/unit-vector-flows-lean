module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCompactVerticalFrame
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactPrincipalReadback
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeCoefficientPairRate
import all JainFirst.Floer.StripDomain

/-! The compact principal of the original finite-neck state is continuous on
the whole original square. Its restriction reads the actual native principal
at both closed strip edges, with the same vertical frame and no replacement
radius. The separate zeroth coefficient is not used to read this principal. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis ContinuationRemovable JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationSection
  FiniteHReadoutTransport JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4400000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "Zcl" => Floer.closedStrip

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- On the exact original compact tube, read the actual center principal
as one compatible family on the whole square. The native pair is formed
with the original held datum and clock; projecting its principal does not
replace its zeroth term, source state, trace, or selected radius. -/
theorem finiteH_fixedCompactPrincipal_readback
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ))
    (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (D₀ : ContinuationData (ωE)) (hω : (ωE).IsNondegenerate)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output) (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Zcl)
    (Fr : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v Fr)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v Fr.matrix)
    (normalize : Ambient → Target) {Oa : Set Ambient} (hOa : IsOpen Oa)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize Oa)
    (hiOa : MapsTo incl univ Oa) (hleft : LeftInverse normalize incl)
    (tag : HilbertParameters) :
    let f := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v Fr.matrix)
    let χ := stripMap f
    let q := continuationPhysicalReadout W C.smoothReadout
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
      ((Fr.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
    let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian (p.1.2, p.2)
    let N (z : Point) := nativeContinuationJetCoefficientPair q (Prod.fst : Feature → Point) Ja V
        (tag, (χ z, fderivWithin ℝ χ Zcl z), (0 : Fibre))
    ContDiffOn ℝ ∞ χ Zcl →
    ∃ J : C(Square, AlmostComplexStructure Fibre),
      (∀ a, (hω.symplecticFormAt (v (mid, mid))).Compatible (J a)) ∧
      (∀ a, J a = (D₀.targetStructure (f a).1 (u.map a)).transport (E a).symm.toLinearEquiv) ∧
      let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
      ContDiffOn ℝ ∞ Jp Zcl ∧ EqOn (fun z ↦ (N z).1) Jp Zcl := by
  dsimp only
  intro hχ
  let f := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v Fr.matrix)
  let χ := stripMap f
  let q := continuationPhysicalReadout W C.smoothReadout
  let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
    ((Fr.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
      (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
  let clock : Feature → Point := Prod.fst
  let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
  let V₀ := continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian
  let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦ V₀ (p.1.2, p.2)
  let N (z : Point) := nativeContinuationJetCoefficientPair q clock Ja V
    (tag, (χ z, fderivWithin ℝ χ Zcl z), (0 : Fibre))
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W C.readout_smooth
  have hCl : ContDiff ℝ ∞ clock := contDiff_fst
  obtain ⟨hAt, hVert, hForm⟩ :=
    finiteH_fixedCompactVerticalFrame W forward T c τ hτ u.map v hvRead Fr hRot C hω
  obtain ⟨J, hJ, hPhysJ, hValue, hJs⟩ := exists_actualCompactPrincipal_of_literalReadout
    D₀ hω incl normalize hOa hN hiOa hleft u.map f clock hCl q hq hAt E hVert
    (hω.symplecticFormAt (v (mid, mid))) hForm hχ
  let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
  have hP : EqOn (fun z ↦ (N z).1) Jp Zcl := by
    intro z _
    let a := continuationIndexCompactifiedPoint z
    change principal q clock Ja (tag, (f a, fderivWithin ℝ χ Zcl z), (0 : Fibre)) =
      (J a).toLinearMap.toContinuousLinearMap
    exact hValue a (fderivWithin ℝ χ Zcl z) tag
  exact ⟨J, hJ, hPhysJ, hJs, hP⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCompactPrincipal_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedCompactPrincipal_readback

end JainFirst.Unconditional.ContinuationActualIndex
