module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHAbsoluteTubeGauge
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingRotationCertificateBridge
public import JainFirst.Unconditional.ContinuationActualIndex.FrozenRotationShear

/-! The two literal finite-neck physical frames are constant after the same
compensating shear, each along its own complete original chord. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 ContinuationRemovable JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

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
local notation "face" d:max => ite (d = true) chordFinish chordStart

/-- The selected finite-H inverse-centre frame, pushed by the original
absolute gauge, reads the physical constant chord frame after the true
complementary shear along all of each frozen face. The clock face is the
original round-trip start for both longitudinal ends, but the chords are
not identified. No derivative or spectral estimate is assumed. -/
theorem finiteH_frozenPhysicalFrame_comp_shear
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ)) (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    (hEnd : ∀ d (t : ChordInterval), u (face d,t) = u (face d,chordStart)) :
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u a) :=
      ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    let x (d : Bool) := u (face d,chordStart)
    let κ (d : Bool) := compactClock forward T (face d)
    let gain (d : Bool) := κ d *
      selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    ∀ d (t : ChordInterval) (w : Fibre),
      (E (face d,t) (continuationIndexFibreShear ((t : ℝ) * gain d) w) : Fibre) =
        E (face d,chordStart) w := by
  intro E x κ gain
  have hEr (a : Square) (w : Fibre) : (E a w : Fibre) =
      mfderiv I I (planarGaugeMotion W (τ a)) (v a) (F.frame a w) := by
    let m := planarGaugeDiffeomorph (D := D) W (τ a)
    change (m.mfderivToContinuousLinearEquiv (by simp) (v a)) (F.frame a w) = _
    exact DFunLike.congr_fun
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe m (by simp) (x := v a)) (F.frame a w)
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u v hvRead
  have hInv (a : Square) : v a = planarGaugeMotion W (-τ a) (u a) := by
    have hh := hPush a
    change planarGaugeMotion W (τ a) (v a) = u a at hh
    calc
      v a = planarGaugeMotion W (-τ a) (planarGaugeMotion W (τ a) (v a)) := by
        rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
      _ = _ := congrArg (planarGaugeMotion W (-τ a)) hh
  let vₚ : C(Square, ℂ) := ⟨fun a ↦ (v a).1.1, v.continuous.fst.fst⟩
  let v₀ : C(Square, UnitSphere) := ⟨fun a ↦ (v a).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun a ↦ (v a).1.2.2, v.continuous.fst.snd.snd⟩
  let vD : C(Square, D → UnitSphere) := ⟨fun a ↦ (v a).2, v.continuous.snd⟩
  obtain ⟨T₀, T₁, Td, _, _, hCert, hMat⟩ := movingFrameRotationData_readMixedStageMatrix v F hRot
  let G := mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td
  have hFrame (a : Square) (w : Fibre) : (F.frame a w : Fibre) = (G.frame a w : Fibre) := by
    let L := mfderiv I 𝓘(ℝ, Ambient) incl (v a)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v a)
    change L (F.frame a w) = L (G.frame a w)
    calc
      _ = F.matrix a w := (F.matrix_eq a w).symm
      _ = G.matrix a w := DFunLike.congr_fun (hMat a) w
      _ = _ := G.matrix_eq a w
  intro d t w
  have hκ : κ d = movingBoundaryClock forward chordStart := by
    change compactClock forward T (face d) = _
    rw [movingBoundaryClock_chordStart]
    cases d
    · exact compactClock_chordStart forward T
    · exact compactClock_chordFinish forward T
  have hTaper (p : ChordInterval) : τ (face d,p) = taperedGaugeClock forward (chordStart,p) := by
    change τ (face d,p) = (1 - (p : ℝ)) * movingBoundaryClock forward chordStart
    rw [hτ, ← hκ]
  have hStart : taperedGaugeClock forward (chordStart,chordStart) =
      movingBoundaryClock forward chordStart := by simp [taperedGaugeClock]
  have hGain : gain d = movingBoundaryClock forward chordStart *
      selectedPlanarProfileDerivative W (planarGaugeMotion W (-movingBoundaryClock forward chordStart) (x d)).1.1 := by
    change κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1 = _
    rw [hκ]
  have hPhysical (p : ChordInterval) :
      ((vₚ.prodMk (v₀.prodMk v₁)).prodMk vD) (face d,p) =
        planarGaugeMotion W (-taperedGaugeClock forward (chordStart,p)) (x d) := by
    change v (face d,p) = _
    exact (hInv (face d,p)).trans (by rw [hEnd d p, hTaper p])
  let A := continuationIndexFibreShear (D := D) ((t : ℝ) * gain d)
  change E (face d,t) (A w) = E (face d,chordStart) w
  rw [hEr (face d,t) (A w), hEr (face d,chordStart) w,
    hFrame (face d,t) (A w), hFrame (face d,chordStart) w, hTaper t, hTaper chordStart, hStart]
  change mfderiv I I (planarGaugeMotion W (taperedGaugeClock forward (chordStart,t))) (v (face d,t))
      (G.frame (face d,t) (continuationIndexFibreShear ((t : ℝ) * gain d) w)) =
    mfderiv I I (planarGaugeMotion W (movingBoundaryClock forward chordStart))
      (v (face d,chordStart)) (G.frame (face d,chordStart) w)
  rw [hGain]
  exact selectedFrozenRotation_complementary_shear_derivative_constant vₚ v₀ v₁ vD T₀ T₁ Td
    W forward d chordStart hCert (x d) hPhysical t w

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenPhysicalFrame_comp_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_frozenPhysicalFrame_comp_shear

end JainFirst.Unconditional.ContinuationActualIndex
