module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingClockJet
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The exact physical taper pushes the retained raw compact-face frame
onto the full true constant chord tangent. This is the original chart
readout at its limiting feature, not a separately chosen cylinder. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "side" out => ite (out = true) chordStart chordFinish

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

def movingContinuationFrozenFeature
    (v : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame i v)
    (out : Bool) (t : ℝ) : Feature :=
  (((if out = true then (-2 : ℝ) else 2),t), (frozenTaperedGaugeClock forward out t,
    cobordismFixedBoundaryFeature i v F.matrix (side out, chordParameter t)))

/-- At the frozen face the physical frame is the literal raw tube frame
followed by the derivative of the originally selected taper. The model
fibre is fixed, even though its actual base point is the true chord. -/
def movingFrozenFrame
    (v : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame i v)
    (out : Bool) (x₀ : Target) (t : ℝ) : Fibre ≃L[ℝ] TangentSpace I x₀ :=
  let a : Square := (side out, chordParameter t)
  let d := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward a)
  ((F.frame a).trans (d.mfderivToContinuousLinearEquiv (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)

/-- At every width time the frozen original moving feature reads the
true physical constant chord and the entire embedded tangent at it. -/
theorem movingFrozenReadoutGeometry
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (u : C(Square, Target))
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (out : Bool) (x₀ : Target)
    (hFace : ∀ τ : ChordInterval, u (side out,τ) = x₀) :
    let v := planarGaugePullbackCenter W forward u
    let χ := movingContinuationFrozenFeature forward v F out
    let q := continuationPhysicalReadout W T.smoothReadout
    ∀ t ∈ Icc (0 : ℝ) 1,
      q (χ t,(0 : Fibre)) = i x₀ ∧
      Injective (vertical q (χ t,(0 : Fibre))) ∧
      (vertical q (χ t,(0 : Fibre))).range = (mfderiv I 𝓘(ℝ, A) i x₀).range ∧
      ∀ w : Fibre, vertical q (χ t,(0 : Fibre)) w =
        mfderiv I 𝓘(ℝ,A) i x₀ (movingFrozenFrame W forward v F out x₀ t w) := by
  dsimp only
  intro t ht
  let v := planarGaugePullbackCenter W forward u
  let a : Square := (side out, chordParameter t)
  let c : C(ChordInterval, ℝ) := ContinuousMap.const _ ((if out = true then (-2 : ℝ) else 2))
  let χ := movingContinuationFrozenFeature forward v F out
  let q := continuationPhysicalReadout W T.smoothReadout
  let m := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward a)
  have he : compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature i v F.matrix) a = χ t := by
    change (((if out = true then (-2 : ℝ) else 2),(chordParameter t : ℝ)),
      (taperedGaugeClock forward a,cobordismFixedBoundaryFeature i v F.matrix a)) = _
    rw [show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht),
      ← frozenTaperedGaugeClock_atFace forward out ht]
    rfl
  have hc' : planarGaugeMotion W (taperedGaugeClock forward a) (v a) = x₀ :=
    (planarGaugePullbackCenter_push W forward u a).trans (hFace (chordParameter t))
  have hc : m (v a) = x₀ := hc' 
  obtain ⟨hI,hQ⟩ := continuationPhysicalReadout_centerFiniteDomain W forward F T c a
  have hCentre : q (χ t,(0 : Fibre)) = i x₀ := by
    rw [← he]
    change continuationPhysicalReadout W T.smoothReadout
      (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix) a,(0 : Fibre)) = i x₀
    exact hQ.trans (congrArg i hc')
  have hInjective : Injective (vertical q (χ t,(0 : Fibre))) := by
    rw [← he]
    exact hI
  let Γ (x : Fibre) := T.tube (a,x)
  have hΓ := ((T.fiber_smooth a 0 (mem_ball_self T.radius_pos)).contMDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self T.radius_pos))).mdifferentiableAt (by simp)
  have hC : Γ 0 = v a := T.center_eq a
  have hEq : (fun x ↦ q (χ t,x)) =ᶠ[𝓝 (0 : Fibre)] (i ∘ m ∘ Γ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)] with x hx
    rw [← he]
    change planarGaugeAmbientMotion W (taperedGaugeClock forward a)
      (T.smoothReadout (cobordismFixedBoundaryFeature i v F.matrix a,x)) = i (m (Γ x))
    rw [← T.exact_readout a x hx, planarGaugeAmbientMotion_inclusion]
    rfl
  have hRaw := hasFDerivAt_fiberDerivative T.smoothReadout
    (T.readout_smooth.differentiable (by simp) (cobordismFixedBoundaryFeature i v F.matrix a,0))
  have hRawEq : (fun x ↦ T.smoothReadout (cobordismFixedBoundaryFeature i v F.matrix a,x))
      =ᶠ[𝓝 (0 : Fibre)] i ∘ Γ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)] with x hx
    exact (T.exact_readout a x hx).symm
  have hRaw' := (((i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : Fibre)
    hΓ.hasMFDerivAt).hasFDerivAt
  have hRead := (hRaw.congr_of_eventuallyEq hRawEq.symm).unique hRaw'
  let H := mfderiv 𝓘(ℝ, Fibre) I Γ 0
  have hΓFrame (w : Fibre) : (H w : Fibre) = F.frame a w := by
    have h := congrArg (fun L : Fibre →L[ℝ] A ↦ L w) hRead
    rw [T.center_deriv, F.matrix_eq] at h
    apply (i).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v a)
    exact (congrArg (fun y : Target ↦ mfderiv I 𝓘(ℝ, A) i y (show Fibre from H w)) hC).symm.trans h.symm
  have hPhys := (((i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : Fibre)
    ((m.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : Fibre) hΓ.hasMFDerivAt)).hasFDerivAt
  have hDiff := hasFDerivAt_fiberDerivative q
    ((contDiff_continuationPhysicalReadout W T.readout_smooth).differentiable (by simp) (χ t,0))
  have hEqL := (hDiff.congr_of_eventuallyEq hEq.symm).unique hPhys
  let G := m.mfderivToContinuousLinearEquiv (by simp) (v a)
  let e := (F.frame a).trans G
  have hFinal (w : Fibre) : vertical q (χ t, (0 : Fibre)) w = mfderiv I 𝓘(ℝ, A) i x₀ (e w) := by
    have h := congrArg (fun L : Fibre →L[ℝ] A ↦ L w) hEqL
    let p (x : Target) (y : Fibre) := mfderiv I 𝓘(ℝ, A) i (m x) (mfderiv I I m x y)
    change vertical q (χ t,(0 : Fibre)) w = p (Γ 0) (H w) at h
    have hA := h.trans ((congrArg (fun z : Target ↦ p z (H w)) hC).trans (congrArg (p (v a)) (hΓFrame w)))
    have hh := DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe m (by simp) (x := v a))
      (F.frame a w)
    have hEnd := congrArg₂ (fun (y : Target) (v : Fibre) ↦ mfderiv I 𝓘(ℝ,A) i y v) hc hh.symm
    exact hA.trans hEnd
  refine ⟨hCentre,hInjective,?_,hFinal⟩
  apply le_antisymm
  · rintro w ⟨v₀,rfl⟩
    exact ⟨e v₀,(hFinal v₀).symm⟩
  · rintro w ⟨v₀,rfl⟩
    exact ⟨e.symm v₀,(hFinal _).trans (congrArg _ (e.apply_symm_apply v₀))⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
