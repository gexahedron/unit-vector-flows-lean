module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenVerticalShearReadback
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeFrozenPairCancellation
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
import all JainFirst.Floer.StripDomain

/-! Apply the original compensating shear in the actual frozen feature; the physical frame then stays constant along the same chord. -/

@[expose] public noncomputable section

open Filter Function Set Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => (Point × (ℝ × CobordismFixedBoundaryFeatures E A))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The two native frozen coefficients of one actual held K chart
satisfy the original time-gauge cancellation on its full physical interior.
The construction changes neither the Hamiltonian nor the chosen frame. -/
theorem retainedMovingFrozenNativeGauge_cancels
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {form : SmoothTwoForm I Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (hZeroMinus : ∀ t x, Pminus.hamiltonian (t,x) = 0)
    (hZeroPlus : ∀ t x, Pplus.hamiltonian (t,x) = 0)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U)
    (hiU : MapsTo i univ U) (hM : ∀ t, F.matrix (face d,t) = F.matrix (face d,mid)) :
    let v := planarGaugePullbackCenter W forward u
    let vₚ : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    let q := continuationPhysicalReadout W T.smoothReadout
    let κ := movingBoundaryClock forward (face d)
    let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
    let b (t : ℝ) : X := ((if d then 2 else -2,t),
      ((1-t)*κ,(t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
    let E₁ (t : ℝ) : E →L[ℝ] E := continuationIndexFibreShear (D := D) (t*gain)
    let P (t : ℝ) := nativeContinuationJetCoefficientPair q Prod.fst
      (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
      (selectedContinuationAmbientHamiltonian i normalize family)
      (a₀,(b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t)),(0 : E))
    ContDiffOn ℝ ∞ (b ∘ Prod.snd) closedStrip →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, (P t).1 (fderiv ℝ E₁ t 1 w) + (P t).2 (E₁ t w) = 0 := by
  dsimp only
  intro T₀ T₁ Td hCert hMat hb
  let v := planarGaugePullbackCenter W forward u
  let q := continuationPhysicalReadout W T.smoothReadout
  let κ := movingBoundaryClock forward (face d)
  let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
  let b (t : ℝ) : X := ((if d then 2 else -2,t),
    ((1-t)*κ,(t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
  let E₁ (t : ℝ) := continuationIndexFibreShear (D := D) (t*gain)
  let e₀ := retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart)
  let C : E →L[ℝ] A := (mfderiv I 𝓘(ℝ,A) i x).comp e₀.toContinuousLinearMap
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let H := selectedContinuationAmbientHamiltonian i normalize family
  have hq := contDiff_continuationPhysicalReadout W T.readout_smooth
  have hJ := contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU (i).contMDiff hN
  have hH := contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω (i).contMDiff hN
  have hE : ContDiff ℝ ∞ E₁ := (contDiff_continuationIndexFibreShear (D := D)).comp
    (contDiff_id.mul contDiff_const)
  have hV := retainedMovingFrozenVerticalFrame_readback hR W forward d u x hFace F T c hc hM
  have hI (t : ℝ) (ht : t ∈ Width) : Injective (vertical q (b t,0)) := (hV t ht).1
  have hAt (t : ℝ) (ht : t ∈ Width) : q (b t,0) = i x := (hV t ht).2.1
  have hFrame := retainedMovingFrozenVerticalFrame_comp_nativeShear hR W forward d u x hFace F T c hc hM
    T₀ T₁ Td hCert hMat
  have hHZ (t : ℝ) (_ : t ∈ Width) (y : A) : H ((a₀,(b t).1),y) = 0 := by
    have hz (k : Target) : (family.data a₀).hamiltonian ((b t).1,k) = 0 := by
      cases d
      · exact ((family.exact_negative a₀).hamiltonian (-2) (by norm_num) t k).trans (hZeroMinus t k)
      · exact ((family.exact_positive a₀).hamiltonian 2 (by norm_num) t k).trans (hZeroPlus t k)
    change mfderiv I 𝓘(ℝ,A) i (normalize y) (form.hamiltonianVectorField
      (fun k ↦ (family.data a₀).hamiltonian ((b t).1,k)) (normalize y)) = 0
    rw [show (fun k ↦ (family.data a₀).hamiltonian ((b t).1,k)) = fun _ ↦ 0 from funext hz,
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,map_zero]
  exact nativeContinuationJetCoefficientPair_zeroHFrozenGauge_cancels q hq Prod.fst contDiff_fst
    hU J H hJ hH a₀ b hb E₁ hE C (i x) (hiU (mem_univ x)) hI hAt hHZ hFrame

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingFrozenNativeGauge_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingFrozenNativeGauge_cancels

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
