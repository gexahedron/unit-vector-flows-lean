module

public import JainFirst.Pairwise.TrineKleinPerturbationWindow
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Symmetric variations in the actual native strip residual

The derivative is taken in the parameter of the constructed family while
the physical strip tube is held fixed. The resulting formula is the native
frame applied to the genuine complex-structure variation on the transverse
velocity. The finite-dimensional compatible tangent lift shows that no
pointwise test direction is lost at a separating point.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "Point" => ℝ × ℝ
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- The parameter derivative is attached to the literal native tube
residual, with its original inverse frame and Hamiltonian. -/
theorem TrineKleinPerturbation.fderiv_pairZerothResidual
    {base : StripData trineProductForm} {C₀ C : ∀ q : Time, EndAt q.2}
    (P : TrineKleinPerturbation base C₀ C)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ TrineArcFibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) :
    let y := S.tube (w, 0)
    let v := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField base w.2 y
    fderiv ℝ (fun b ↦ S.pairZerothResidualInFrame (P.data b) w 0) 0 P.direction =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism y))
          (C₀ (w.2, y)) (trineKleinCayleySum C (w.2, y)) v) := by
  let y := S.tube (w, 0)
  let v : TrineArcFibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField base w.2 y
  let a : TrineArcFibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (1, 0)
  let frame : TrineArcFibre ≃L[ℝ] TrineArcFibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  let Jp (b : ℝ) : End := (P.data b).complexStructure.tangentEndomorphism (w.2, y)
  have hEq : (fun b ↦ S.pairZerothResidualInFrame (P.data b) w 0) =
      fun b ↦ frame (a + Jp b v) := by
    funext b
    simp only [SpatialStripTube.pairZerothResidualInFrame,
      dite_eq_left (mem_ball_self S.radius_pos), P.sameHamiltonian b]
    rfl
  have hJp : DifferentiableAt ℝ Jp 0 := (P.derivative (w.2, y)).1
  have hEval := (ContinuousLinearMap.apply ℝ TrineArcFibre v).hasFDerivAt.comp 0 hJp.hasFDerivAt
  have hD := frame.toContinuousLinearMap.hasFDerivAt.comp 0 (hEval.const_add a)
  have he := DFunLike.congr_fun hD.fderiv P.direction
  change fderiv ℝ (fun b ↦ frame (a + Jp b v)) 0 P.direction =
    frame (fderiv ℝ Jp 0 P.direction v) at he
  rw [hEq]
  exact he.trans (congrArg (fun A : End ↦ frame (A v)) (P.derivative (w.2, y)).2)

/-- At every valid compatible Cayley coefficient, its differential can
send any nonzero tangent vector to any prescribed tangent vector. -/
theorem exists_trineCayleyDirection_apply_eq (p : TrineProduct)
    (C₀ : EndAt p)
    (hC₀ : C₀.toLinearMap ∈ ((hσ).symplecticFormAt p).compatibleCayleyBall
      ((J₀).almostComplexStructureAt p))
    (v : TangentSpace I₃ p) (hv : v ≠ 0) (w : TangentSpace I₃ p) :
    ∃ A : EndAt p,
      A.toLinearMap ∈ ((hσ).symplecticFormAt p).compatibleTangentSpace
        ((J₀).almostComplexStructureAt p) ∧
      fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism p)) C₀ A v = w := by
  let sigmaX : SymplecticForm TrineArcFibre := (hσ).symplecticFormAt p
  let j : AlmostComplexStructure TrineArcFibre := (J₀).almostComplexStructureAt p
  have hj : sigmaX.Compatible j := triangleProductStructure_compatible.compatibleAt p
  let k := (hj.compatibleCayleyEquiv.symm ⟨C₀.toLinearMap, hC₀⟩).val
  have hk : sigmaX.Compatible k := (hj.compatibleCayleyEquiv.symm ⟨C₀.toLinearMap, hC₀⟩).property
  obtain ⟨Y, hY, hYv⟩ := hk.exists_mem_compatibleTangentSpace_apply_eq hv w
  let Yc : End := LinearMap.toContinuousLinearMap Y
  have hYc : Yc.toLinearMap ∈ sigmaX.compatibleTangentSpace k := hY
  obtain ⟨hA, hDeriv⟩ := compatibleCayley_tangentLift hj (show End from C₀) hC₀ Yc hYc
  let A : End := Ring.inverse
    (LinearMap.toContinuousLinearMap k.toLinearMap +
      LinearMap.toContinuousLinearMap j.toLinearMap) * Yc * (1 - (show End from C₀))
  change A ∈ compatibleCayleyDirections sigmaX j at hA
  change fderiv ℝ (compatibleCayleyFormula (LinearMap.toContinuousLinearMap j.toLinearMap)) C₀ A =
    Yc at hDeriv
  have hRef : LinearMap.toContinuousLinearMap j.toLinearMap = (J₀).toEndomorphism p := by
    rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
    exact SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap J₀ p
  rw [hRef] at hDeriv
  obtain ⟨hAt, hAs⟩ := mem_compatibleCayleyDirections.1 hA
  refine ⟨A, (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hAt).2 hAs, ?_⟩
  rw [hDeriv]
  exact hYv

/-- The pointwise parameter action is available at every smooth invariant
valid Cayley base, while all data on the frozen region are retained exactly.
The companion terms vanish along the entire compactified strip. -/
theorem exists_trineKlein_localizedParameterHit_at_valid_base
    (base : StripData trineProductForm) (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) (C₀ q))
    (hC₀ρ : nativeEndPullback ambientAntipodeDiffeomorph C₀ = C₀)
    (hC₀P : nativeEndPullback swapLast C₀ = C₀)
    (u : C(ChordInterval × ChordInterval, TrineProduct))
    (K : Set TrineProduct) (hK : IsClosed K)
    (hKρ : ∀ p, ambientAntipode p ∈ K ↔ p ∈ K)
    (hKP : ∀ p, swapLast p ∈ K ↔ p ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u (s, t) ∉ K)
    (hρ : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (u (r, t)))
    (hP : ∀ r : ChordInterval, u (s, t) ≠ swapLast (u (r, t)))
    (hρP : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (swapLast (u (r, t))))
    (v : TangentSpace I₃ (u (s, t))) (hv : v ≠ 0) (w : TangentSpace I₃ (u (s, t))) :
    ∃ C : ∀ q : Time, EndAt q.2, ∃ P : TrineKleinPerturbation base C₀ C,
      (∀ (b : ℝ) (q : Time), q.2 ∈ K →
        (P.data b).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      (∀ r q : ChordInterval,
        trineKleinCayleySum C ((q : ℝ), u (r, q)) = C ((q : ℝ), u (r, q))) ∧
      fderiv ℝ (fun b ↦ (show TrineArcFibre from
        (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)) v)) 0 P.direction = w := by
  obtain ⟨A, hA, hAv⟩ := exists_trineCayleyDirection_apply_eq (u (s, t))
    (C₀ ((t : ℝ), u (s, t))) (hC₀ ((t : ℝ), u (s, t))) v hv w
  obtain ⟨C, hCs, hCc, hCoff, hFrozen, hValue, hAlong⟩ :=
    exists_trineKlein_localizedField u K hK hKρ hKP s t ht hpK hρ hP hρP A hA
  obtain ⟨P⟩ := exists_trineKleinPerturbation base C₀ C hC₀ hSmooth₀ hBase hC₀ρ hC₀P hCc hCs hCoff
  refine ⟨C, P, (fun b q hq ↦ P.frozen b q (hFrozen q hq)), hAlong, ?_⟩
  have hDiff := (P.derivative ((t : ℝ), u (s, t))).1
  have hEval := (ContinuousLinearMap.apply ℝ TrineArcFibre v).hasFDerivAt.comp 0 hDiff.hasFDerivAt
  have he := DFunLike.congr_fun hEval.fderiv P.direction
  change fderiv ℝ (fun b ↦ (show TrineArcFibre from
    (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)) v)) 0 P.direction =
      fderiv ℝ (fun b ↦ (show End from
        (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)))) 0 P.direction v at he
  refine he.trans ?_
  have hD := congrArg (fun A : End ↦ A v) (P.derivative ((t : ℝ), u (s, t))).2
  rw [hValue] at hD
  exact hD.trans hAv

/-- At a separating point, the constructed symmetric family has arbitrary
actual parameter action on every nonzero target tangent vector. -/
theorem exists_trineKlein_localizedParameterHit
    (ε : ℝ) (u : C(ChordInterval × ChordInterval, TrineProduct))
    (K : Set TrineProduct) (hK : IsClosed K)
    (hKρ : ∀ p, ambientAntipode p ∈ K ↔ p ∈ K)
    (hKP : ∀ p, swapLast p ∈ K ↔ p ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u (s, t) ∉ K)
    (hρ : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (u (r, t)))
    (hP : ∀ r : ChordInterval, u (s, t) ≠ swapLast (u (r, t)))
    (hρP : ∀ r : ChordInterval, u (s, t) ≠ ambientAntipode (swapLast (u (r, t))))
    (v : TangentSpace I₃ (u (s, t))) (hv : v ≠ 0) (w : TangentSpace I₃ (u (s, t))) :
    ∃ C : ∀ q : Time, EndAt q.2, ∃ P : TrineKleinPerturbation (heightData ε) 0 C,
      (∀ (b : ℝ) (q : Time), q.2 ∈ K →
        (P.data b).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2) ∧
      fderiv ℝ (fun b ↦ (show TrineArcFibre from
        (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)) v)) 0 P.direction = w := by
  obtain ⟨A, hA, hAv⟩ := exists_trineCayleyDirection_apply_eq (u (s, t)) 0
    (triangleProductStructure_compatible.compatibleAt (u (s, t))).tames.zero_mem_compatibleCayleyBall v hv w
  obtain ⟨C, P, hValue, hFrozen, _⟩ :=
    exists_trineKlein_localizedPerturbation ε u K hK hKρ hKP s t ht hpK hρ hP hρP A hA
  refine ⟨C, P, hFrozen, ?_⟩
  have hDiff := (P.derivative ((t : ℝ), u (s, t))).1
  have hEval := (ContinuousLinearMap.apply ℝ TrineArcFibre v).hasFDerivAt.comp 0 hDiff.hasFDerivAt
  have he := DFunLike.congr_fun hEval.fderiv P.direction
  change fderiv ℝ (fun b ↦ (show TrineArcFibre from
    (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)) v)) 0 P.direction =
      fderiv ℝ (fun b ↦ (show End from
        (P.data b).complexStructure.tangentEndomorphism ((t : ℝ), u (s, t)))) 0 P.direction v at he
  refine he.trans ?_
  have hD := congrArg (fun A : End ↦ A v) (P.derivative ((t : ℝ), u (s, t))).2
  rw [hValue] at hD
  exact hD.trans hAv

end JainFirst.Pairwise.TrineAmbient
