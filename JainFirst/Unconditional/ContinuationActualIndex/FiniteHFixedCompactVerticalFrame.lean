module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHAbsoluteTubeGauge
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingRotationCertificateBridge
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The exact finite-neck gauge pushes the retained compact tube's vertical frame
over the full compactified square. The same certified frame gives one fixed
physical symplectic form, including on both complete frozen chord paths. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 ContinuationRemovable JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeSelectedContinuationSection FiniteHReadoutTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 6200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- At every point of the original compact square, the same finite-neck readout
has the literal pushed center, whole vertical differential, and constant
symplectic form of the supplied certified inverse-center frame. -/
theorem finiteH_fixedCompactVerticalFrame
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ))
    (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
    (hω : (ωE).IsNondegenerate) :
    let f := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix)
    let q := continuationPhysicalReadout W C.smoothReadout
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u a) :=
      ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    (∀ a, q (f a, (0 : Fibre)) = incl (u a)) ∧
    (∀ a w, vertical q (f a, (0 : Fibre)) w = mfderiv I 𝓘(ℝ, Ambient) incl (u a) (E a w)) ∧
    ∀ a, (hω.symplecticFormAt (u a)).transport (E a).symm.toLinearEquiv =
      hω.symplecticFormAt (v (mid, mid)) := by
  dsimp only
  let base := cobordismFixedBoundaryFeature incl v F.matrix
  let f := clockedPhysicalFeature c τ base
  let q := continuationPhysicalReadout W C.smoothReadout
  let m (a : Square) := planarGaugeDiffeomorph (D := D) W (τ a)
  let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u a) :=
    ((F.frame a).trans ((m a).mfderivToContinuousLinearEquiv (by simp) (v a)) :
      Fibre ≃L[ℝ] Fibre)
  have hPush (a : Square) : m a (v a) = u a :=
    finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u v hvRead a
  have hRawVal (a : Square) : C.smoothReadout (base a, (0 : Fibre)) = incl (v a) :=
    (C.exact_readout a 0 (mem_ball_self C.radius_pos)).symm.trans (congrArg incl (C.center_eq a))
  have hAt (a : Square) : q (f a, (0 : Fibre)) = incl (u a) := by
    change planarGaugeAmbientMotion W (τ a) (C.smoothReadout (base a, 0)) = _
    rw [hRawVal, planarGaugeAmbientMotion_inclusion]
    exact congrArg (incl : Target → Ambient) (hPush a)
  have hE (a : Square) (y : Fibre) : (E a y : Fibre) =
      mfderiv I I (planarGaugeMotion W (τ a)) (v a) (F.frame a y) := by
    change ((m a).mfderivToContinuousLinearEquiv (by simp) (v a)) (F.frame a y) = _
    exact DFunLike.congr_fun
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe (m a) (by simp) (x := v a)) (F.frame a y)
  refine ⟨hAt, ?_, ?_⟩
  · intro a y
    let mA : Ambient → Ambient := planarGaugeAmbientMotion (D := D) W (τ a)
    have hA : ContDiff ℝ ∞ mA :=
      (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
    have hRaw := hasFDerivAt_fiberDerivative C.smoothReadout
      (C.readout_smooth.differentiable (by simp) (base a, 0))
    have hQ := hasFDerivAt_fiberDerivative q
      ((contDiff_continuationPhysicalReadout W C.readout_smooth).differentiable (by simp) (f a, 0))
    have hChain := (hA.differentiable (by simp) (C.smoothReadout (base a, 0))).hasFDerivAt.comp
      (0 : Fibre) hRaw
    have hDerivative : vertical q (f a, (0 : Fibre)) =
        (fderiv ℝ mA (incl (v a))).comp (F.matrix a) := by
      have h : vertical q (f a, (0 : Fibre)) =
          (fderiv ℝ mA (C.smoothReadout (base a, 0))).comp (fiberDerivative C.smoothReadout (base a, 0)) :=
        hQ.unique hChain
      rw [hRawVal] at h
      exact h.trans (congrArg ((fderiv ℝ mA (incl (v a))).comp) (C.center_deriv a))
    let w : Fibre := F.frame a y
    have hma : MDifferentiableAt 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) mA (incl (v a)) :=
      (hA.differentiable (by simp) _).mdifferentiableAt
    have hm : MDifferentiableAt I I (m a : Target → Target) (v a) :=
      (m a).contMDiff.mdifferentiableAt (by simp)
    have hi := (incl).contMDiff.mdifferentiableAt (by simp) (x := v a)
    have hi' := (incl).contMDiff.mdifferentiableAt (by simp) (x := m a (v a))
    have hComp : mA ∘ (incl : Target → Ambient) = (incl : Target → Ambient) ∘ m a :=
      funext fun p ↦ planarGaugeAmbientMotion_inclusion W (τ a) p
    have hLeft := mfderiv_comp_apply (v a) hma hi w
    have hRight := mfderiv_comp_apply (v a) hi' hm w
    rw [hComp, mfderiv_eq_fderiv] at hLeft
    let L (p : Target) (x : Fibre) : Ambient := mfderiv I 𝓘(ℝ, Ambient) incl p x
    calc
      _ = fderiv ℝ mA (incl (v a)) (F.matrix a y) := DFunLike.congr_fun hDerivative y
      _ = L (m a (v a)) (mfderiv I I (m a) (v a) w) := by
        rw [F.matrix_eq]
        exact hLeft.symm.trans hRight
      _ = L (m a (v a)) (E a y) := congrArg (L (m a (v a))) (hE a y).symm
      _ = L (u a) (E a y) := congrArg (fun p : Target ↦ L p (E a y)) (hPush a)
  · intro a
    let vₚ : C(Square, ℂ) := ⟨fun p ↦ (v p).1.1, v.continuous.fst.fst⟩
    let v₀ : C(Square, UnitSphere) := ⟨fun p ↦ (v p).1.2.1, v.continuous.fst.snd.fst⟩
    let v₁ : C(Square, UnitSphere) := ⟨fun p ↦ (v p).1.2.2, v.continuous.fst.snd.snd⟩
    let vD : C(Square, D → UnitSphere) := ⟨fun p ↦ (v p).2, v.continuous.snd⟩
    obtain ⟨T₀, T₁, Td, _, _, _, hMat⟩ := movingFrameRotationData_readMixedStageMatrix v F hRot
    let G := mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td
    have hF (y : Fibre) : (F.frame a y : Fibre) = (G.frame a y : Fibre) := by
      let L := mfderiv I 𝓘(ℝ, Ambient) incl (v a)
      apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v a)
      change L (F.frame a y) = L (G.frame a y)
      calc
        _ = F.matrix a y := (F.matrix_eq a y).symm
        _ = G.matrix a y := DFunLike.congr_fun (hMat a) y
        _ = _ := G.matrix_eq a y
    let g : Target → Target := planarGaugeMotion W (τ a)
    let B (y : Fibre) : Fibre := mfderiv I I g (v a) (G.frame a y)
    have hEB (y : Fibre) : (E a y : Fibre) = B y :=
      (hE a y).trans (congrArg (fun z : Fibre ↦ (mfderiv I I g (v a) z : Fibre)) (hF y))
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change ((hω.symplecticFormAt (u a)).transport (E a).symm.toLinearEquiv) y z =
      hω.symplecticFormAt (v (mid, mid)) y z
    rw [SymplecticForm.transport_apply]
    change hω.symplecticFormAt (u a) (E a y) (E a z) = hω.symplecticFormAt (v (mid, mid)) y z
    erw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    let Aeval (p : Target) (x y : Fibre) : ℝ := (ωE).eval₂ p x y
    change Aeval (u a) (E a y) (E a z) = Aeval (v (mid, mid)) y z
    calc
      _ = Aeval (u a) (B y) (B z) := congrArg₂ (Aeval (u a)) (hEB y) (hEB z)
      _ = Aeval (g (v a)) (B y) (B z) :=
        congrArg (fun p ↦ Aeval p (B y) (B z)) (hPush a).symm
      _ = Aeval (v a) (G.frame a y) (G.frame a z) :=
        ContinuationCentralSmallEnergy.planarGaugeMotion_preserves_native_form W (τ a) (v a) (G.frame a y) (G.frame a z)
      _ = _ := mixedStageCobordismRelativeProductRotationFrame_area D vₚ v₀ v₁ vD T₀ T₁ Td a y z

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCompactVerticalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedCompactVerticalFrame

end JainFirst.Unconditional.ContinuationActualIndex
