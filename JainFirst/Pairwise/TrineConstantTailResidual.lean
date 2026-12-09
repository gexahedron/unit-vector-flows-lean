module

public import JainFirst.Pairwise.TrineConstantContinuation
public import JainFirst.Pairwise.TrineLocalStripEquation
public import TauCeti.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Pairwise.TrineConstantTube
import all JainFirst.Pairwise.TrineConstantSection
import all JainFirst.Floer.ContinuationCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Pointwise constant-chord coordinate equations before any weighted membership.

All maps here are arbitrary differentiable coordinate maps. The chart formula
is proved at an ordinary finite point, then restricted by local equality to an
actual strip or continuation strip. No Sobolev completion, weighted jet, or
smooth-core realization is a hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2 Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "K" => trineArcCoordinates

/-- The actual sphere-valued map in the fixed native chart, without a
compactified square or a weighted representative. -/
def trineConstantTailMap (other input : Bool) (ξ : Point → Fibre) : Point → TrineProduct :=
  fun w ↦ trineArcChart other false (trineConstantTranslation input (ξ w))

/-- The geometric ordinary-strip expression for an arbitrary finite-coordinate map. -/
def trineConstantTailOrdinaryResidual (B : StripData trineProductForm)
    (u : Point → TrineProduct) (w : Point) : TangentSpace I₃ (u w) :=
  mfderiv IP I₃ u w (1, 0) +
    B.complexStructure.tangentEndomorphism (w.2, u w)
      (mfderiv IP I₃ u w (0, 1) -
        trineProductForm.hamiltonianVectorField (fun p ↦ B.hamiltonian (w.2, p)) (u w))

/-- The geometric continuation expression for an arbitrary finite-coordinate map. -/
def trineConstantTailContinuationResidual (A : ContinuationData trineProductForm)
    (u : Point → TrineProduct) (w : Point) : TangentSpace I₃ (u w) :=
  mfderiv IP I₃ u w (1, 0) +
    A.complexStructure.tangentEndomorphism (w, u w)
      (mfderiv IP I₃ u w (0, 1) -
        trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p)) (u w))

/-- The unweighted nonlinear model expression, using an actual derivative. -/
def trineConstantTailModelResidual (input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (L : Point →L[ℝ] Fibre) (w : Point) : Fibre :=
  L (1, 0) + trineArcPrincipal (L (0, 1)) +
    trineArcDisplacement ε (trineConstantAngle input, ξ w)

/-- A germ of the actual map determines the full ordinary geometric expression. -/
theorem trineConstantTailOrdinaryResidual_congr (B : StripData trineProductForm)
    {u v : Point → TrineProduct} {w : Point} (h : u =ᶠ[𝓝 w] v) :
    trineConstantTailOrdinaryResidual B u w = trineConstantTailOrdinaryResidual B v w := by
  have hD (a : Point) : (mfderiv IP I₃ u w a : Fibre) = (mfderiv IP I₃ v w a : Fibre) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IP) (I' := I₃)) a
  let F : TrineProduct → Fibre → Fibre → Fibre := fun p ds dt ↦
    Add.add (α := Fibre) ds
      (show Fibre from B.complexStructure.tangentEndomorphism (w.2, p)
        (Sub.sub (α := Fibre) dt
          (show Fibre from trineProductForm.hamiltonianVectorField (fun q ↦ B.hamiltonian (w.2, q)) p)))
  change F (u w) (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)) =
    F (v w) (mfderiv IP I₃ v w (1, 0)) (mfderiv IP I₃ v w (0, 1))
  exact (congrArg (fun p ↦ F p (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)))
    h.eq_of_nhds).trans (congrArg₂ (F (v w)) (hD (1, 0)) (hD (0, 1)))

/-- The continuation expression likewise depends only on the ordinary map germ. -/
theorem trineConstantTailContinuationResidual_congr (A : ContinuationData trineProductForm)
    {u v : Point → TrineProduct} {w : Point} (h : u =ᶠ[𝓝 w] v) :
    trineConstantTailContinuationResidual A u w = trineConstantTailContinuationResidual A v w := by
  have hD (a : Point) : (mfderiv IP I₃ u w a : Fibre) = (mfderiv IP I₃ v w a : Fibre) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IP) (I' := I₃)) a
  let F : TrineProduct → Fibre → Fibre → Fibre := fun p ds dt ↦
    Add.add (α := Fibre) ds
      (show Fibre from A.complexStructure.tangentEndomorphism (w, p)
        (Sub.sub (α := Fibre) dt
          (show Fibre from trineProductForm.hamiltonianVectorField (fun q ↦ A.hamiltonian (w, q)) p)))
  change F (u w) (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)) =
    F (v w) (mfderiv IP I₃ v w (1, 0)) (mfderiv IP I₃ v w (0, 1))
  exact (congrArg (fun p ↦ F p (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)))
    h.eq_of_nhds).trans (congrArg₂ (F (v w)) (hD (1, 0)) (hD (0, 1)))

/-- The native ordinary residual is the actual chart differential applied to
`∂s ξ + J ∂t ξ + F(q₀,ξ)`, before any weighted membership is known. -/
theorem trineConstantTail_residual (other input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre)
    (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false)) :
    trineConstantTailOrdinaryResidual (globalData ε) (trineConstantTailMap other input ξ) w =
      mfderiv IS I₃ (trineArcChart other false) (trineConstantTranslation input (ξ w))
        (K (trineConstantTailModelResidual input ε ξ L w)) := by
  let Φ := trineArcChart other false
  let u : Point → Space := fun w' ↦ trineConstantTranslation input (ξ w')
  have hu : u w ∈ Φ.source :=
    trineConstantTranslation_mem_chart other input (ball_subset_closedBall hball)
  let z := trineArcChartReadback other false (u w) hu
  have hz := trineArcChart_readback_spec other false (u w) hu
  have hMapAt : trineConstantTailMap other input ξ w = circleMap other z :=
    trineArcChart_apply_coe other false z
  have hu' : HasFDerivAt u (trineArcCoordinates.toContinuousLinearMap.comp L) w :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt.comp w hξ).const_add _
  have hφ := Φ.mdifferentiableAt (by simp) hu
  have hDerivative (a : Point) :
      mfderiv IP I₃ (trineConstantTailMap other input ξ) w a =
        mfderiv IS I₃ (circleMap other) z (K (L a)) := by
    change mfderiv IP I₃ ((Φ : Space → TrineProduct) ∘ u) w a = _
    rw [mfderiv_comp_apply w hφ hu'.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hu'.fderiv]
    exact DFunLike.congr_fun (trineArcChart_mfderiv_coe other false z) _
  unfold trineConstantTailOrdinaryResidual
  rw [hDerivative, hDerivative, hMapAt,
    globalData_circleMap_residual other ε w.2 z hz.2.1 hz.2.2]
  change _ = mfderiv IS I₃ Φ (u w) _
  rw [show (mfderiv IS I₃ Φ (u w) : Space →L[ℝ] Fibre) =
    mfderiv IS I₃ (circleMap other) z from trineArcChart_mfderiv_coe other false z]
  unfold trineConstantTailModelResidual
  rw [trineConstant_displacement_residual]
  rfl

/-- The actual chart differential is injective, so an ordinary geometric
solution satisfies the semilinear coordinate equation without a decay premise. -/
theorem trineConstantTail_model_eq_zero (other input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre)
    (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (heq : trineConstantTailOrdinaryResidual (globalData ε)
      (trineConstantTailMap other input ξ) w = 0) :
    trineConstantTailModelResidual input ε ξ L w = 0 := by
  have hx := trineConstantTranslation_mem_chart other input (ball_subset_closedBall hball)
  let e := trineArcFibreDerivative other false (trineConstantTranslation input (ξ w)) hx
  have he : ∀ v : Fibre, e v =
      mfderiv IS I₃ (trineArcChart other false) (trineConstantTranslation input (ξ w)) (K v) :=
    fun v ↦ DFunLike.congr_fun
      (trineArcChartDerivative_eq_mfderiv other false (trineConstantTranslation input (ξ w)) hx) (K v)
  apply e.injective
  rw [map_zero, he, ← trineConstantTail_residual other input ε ξ w L hξ hball]
  exact heq

/-- An arbitrary actual native strip in the fixed chart satisfies the model
PDE at every differentiable point. Local equality replaces weighted membership. -/
theorem trineConstantTail_strip_equation (other input : Bool) (ε : ℝ)
    {a b : HamiltonianChord (globalData ε) globalTrine globalEquators}
    (u : Strip (globalData ε) a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ) :
    trineConstantTailModelResidual input ε ξ L w = 0 := by
  apply trineConstantTail_model_eq_zero other input ε ξ w L hξ hball
  have heq : trineConstantTailOrdinaryResidual (globalData ε) (stripMap u.map) w = 0 :=
    u.equation w hw
  exact (trineConstantTailOrdinaryResidual_congr (globalData ε) hmap).symm.trans heq

/-- Pointwise continuation coefficient equality suffices. In particular, the
coefficients may vary arbitrarily inside the same tube at other strip lengths. -/
theorem trineConstantTail_continuation_residual_of_coefficients (other input : Bool) (ε : ℝ)
    (A : ContinuationData trineProductForm) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hH : trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
      (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w))
    (hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
      A.complexStructure.tangentEndomorphism (w, trineConstantTailMap other input ξ w) v =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, trineConstantTailMap other input ξ w) v) :
    trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w =
      mfderiv IS I₃ (trineArcChart other false) (trineConstantTranslation input (ξ w))
        (K (trineConstantTailModelResidual input ε ξ L w)) := by
  have heq : trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryResidual (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailContinuationResidual trineConstantTailOrdinaryResidual
    rw [hH, hJ]
  exact heq.trans (trineConstantTail_residual other input ε ξ w L hξ hball)

/-- An arbitrary prescribed ordinary datum needs to agree only at the current
point. This supports local tail prescriptions without any global model premise. -/
theorem trineConstantTail_strip_equation_of_coefficients (other input : Bool) (ε : ℝ)
    (B : StripData trineProductForm)
    {a b : HamiltonianChord B globalTrine globalEquators} (u : Strip B a b)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ)
    (hH : trineProductForm.hamiltonianVectorField (fun p ↦ B.hamiltonian (w.2, p))
      (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w))
    (hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
      B.complexStructure.tangentEndomorphism (w.2, trineConstantTailMap other input ξ w) v =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, trineConstantTailMap other input ξ w) v) :
    trineConstantTailModelResidual input ε ξ L w = 0 := by
  apply trineConstantTail_model_eq_zero other input ε ξ w L hξ hball
  have heq : trineConstantTailOrdinaryResidual B (stripMap u.map) w = 0 := u.equation w hw
  have hraw : trineConstantTailOrdinaryResidual B (trineConstantTailMap other input ξ) w = 0 :=
    (trineConstantTailOrdinaryResidual_congr B hmap).symm.trans heq
  have hres : trineConstantTailOrdinaryResidual B (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryResidual (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailOrdinaryResidual
    rw [hH, hJ]
  exact hres.symm.trans hraw

/-- Only the continuation coefficients at the point under consideration are
prescribed. This applies independently at either cylindrical end. -/
theorem trineConstantTail_continuation_equation_of_coefficients (other input : Bool) (ε : ℝ)
    (A : ContinuationData trineProductForm)
    {lower upper : ChordInterval → Set TrineProduct} {a b : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ)
    (hH : trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
      (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w))
    (hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
      A.complexStructure.tangentEndomorphism (w, trineConstantTailMap other input ξ w) v =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, trineConstantTailMap other input ξ w) v) :
    trineConstantTailModelResidual input ε ξ L w = 0 := by
  have heq : trineConstantTailContinuationResidual A (stripMap u.map) w = 0 := u.equation w hw
  have hraw : trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w = 0 :=
    (trineConstantTailContinuationResidual_congr A hmap).symm.trans heq
  apply trineConstantTail_model_eq_zero other input ε ξ w L hξ hball
  rw [trineConstantTail_residual other input ε ξ w L hξ hball,
    ← trineConstantTail_continuation_residual_of_coefficients other input ε A ξ w L hξ hball hH hJ]
  exact hraw

/-- Fixed-local continuation has the same pointwise residual for an arbitrary
coordinate map. Only nonlinear coefficient equality on the tube is used. -/
theorem trineConstantTail_continuation_residual (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre)
    (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false)) :
    trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w =
      mfderiv IS I₃ (trineArcChart other false) (trineConstantTranslation input (ξ w))
        (K (trineConstantTailModelResidual input ε ξ L w)) := by
  have hH := hA.1 w (ξ w) hball
  have hJ := hA.2 w (ξ w) hball
  change trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
    (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w) at hH
  change ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
    A.complexStructure.tangentEndomorphism (w, trineConstantTailMap other input ξ w) v =
      (globalData ε).complexStructure.tangentEndomorphism
        (w.2, trineConstantTailMap other input ξ w) v at hJ
  have heq : trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryResidual (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailContinuationResidual trineConstantTailOrdinaryResidual
    rw [hH, hJ]
  exact heq.trans (trineConstantTail_residual other input ε ξ w L hξ hball)

/-- An actual fixed-local continuation strip obeys the same nonlinear model
PDE in every local coordinate lift, without a weighted realization premise. -/
theorem trineConstantTail_continuation_equation (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    {lower upper : ChordInterval → Set TrineProduct} {a b : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ) :
    trineConstantTailModelResidual input ε ξ L w = 0 := by
  have heq : trineConstantTailContinuationResidual A (stripMap u.map) w = 0 :=
    u.equation w hw
  have hraw : trineConstantTailContinuationResidual A (trineConstantTailMap other input ξ) w = 0 :=
    (trineConstantTailContinuationResidual_congr A hmap).symm.trans heq
  have hordinary : trineConstantTailOrdinaryResidual (globalData ε)
      (trineConstantTailMap other input ξ) w = 0 := by
    rw [trineConstantTail_residual other input ε ξ w L hξ hball,
      ← trineConstantTail_continuation_residual other input ε δ hδ A hA ξ w L hξ hball]
    exact hraw
  exact trineConstantTail_model_eq_zero other input ε ξ w L hξ hball hordinary

/-- Interior points of a locally smooth closed-strip coordinate lift have the
canonical closed-strip derivative, without any global coordinate extension. -/
theorem trineConstantTail_hasFDerivAt_within {U : Set Point} (hU : IsOpen U)
    {ξ : Point → Fibre} (hξ : ContDiffOn ℝ ∞ ξ (U ∩ Floer.closedStrip))
    {w : Point} (hwU : w ∈ U) (hw : w ∈ Floer.openStrip) :
    HasFDerivAt ξ (fderivWithin ℝ ξ Floer.closedStrip w) w := by
  have hwc : w ∈ Floer.closedStrip := ⟨hw.1.le, hw.2.le⟩
  have hn : Floer.closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
  have hN : U ∩ Floer.closedStrip ∈ 𝓝 w := inter_mem (hU.mem_nhds hwU) hn
  have hξ' := (((hξ w ⟨hwU, hwc⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt).hasFDerivAt hN
  rw [fderivWithin_of_mem_nhds hn]
  exact hξ'.differentiableAt.hasFDerivAt

/-- A local open-set version on an actual ordinary tail, stated with the
canonical closed-strip derivatives used by the decay estimates. -/
theorem trineConstantTail_strip_equation_on_open (other input : Bool) (ε : ℝ)
    {a b : HamiltonianChord (globalData ε) globalTrine globalEquators}
    (u : Strip (globalData ε) a b) {U : Set Point} (hU : IsOpen U)
    (ξ : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ (U ∩ Floer.closedStrip))
    (hmap : EqOn (stripMap u.map) (trineConstantTailMap other input ξ) (U ∩ Floer.closedStrip))
    {w : Point} (hwU : w ∈ U) (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false)) :
    fderivWithin ℝ ξ Floer.closedStrip w (1, 0) +
      trineArcPrincipal (fderivWithin ℝ ξ Floer.closedStrip w (0, 1)) +
      trineArcDisplacement ε (trineConstantAngle input, ξ w) = 0 := by
  apply trineConstantTail_strip_equation other input ε u ξ w
    (fderivWithin ℝ ξ Floer.closedStrip w)
    (trineConstantTail_hasFDerivAt_within hU hξ hwU hw) hw hball
  have hn : Floer.closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
  exact mem_of_superset (inter_mem (hU.mem_nhds hwU) hn) (fun z hz ↦ hmap hz)

/-- The corresponding local open-set statement for every actual continuation
strip whose nonlinear coefficients are fixed on the tube. -/
theorem trineConstantTail_continuation_equation_on_open (other input : Bool)
    (ε δ : ℝ) (hδ : 0 ≤ δ) (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    {lower upper : ChordInterval → Set TrineProduct} {a b : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper a b) {U : Set Point} (hU : IsOpen U)
    (ξ : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ (U ∩ Floer.closedStrip))
    (hmap : EqOn (stripMap u.map) (trineConstantTailMap other input ξ) (U ∩ Floer.closedStrip))
    {w : Point} (hwU : w ∈ U) (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false)) :
    fderivWithin ℝ ξ Floer.closedStrip w (1, 0) +
      trineArcPrincipal (fderivWithin ℝ ξ Floer.closedStrip w (0, 1)) +
      trineArcDisplacement ε (trineConstantAngle input, ξ w) = 0 := by
  apply trineConstantTail_continuation_equation other input ε δ hδ A hA u ξ w
    (fderivWithin ℝ ξ Floer.closedStrip w)
    (trineConstantTail_hasFDerivAt_within hU hξ hwU hw) hw hball
  have hn : Floer.closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
  exact mem_of_superset (inter_mem (hU.mem_nhds hwU) hn) (fun z hz ↦ hmap hz)


/-- The nonlinear force has exactly one active coordinate pair. -/
theorem trineConstantTailDisplacement_coordinates (ε : ℝ) (input : Bool) (v : Fibre) :
    K (trineArcDisplacement ε (trineConstantAngle input, v)) =
      (balancedForce ε ((trineConstantAngle input, 0) + (K v).1), (0 : Plane × Plane)) := by
  unfold trineArcDisplacement
  rw [trineArcCoordinates.apply_symm_apply, trineConstantPotential_axis_zero, sub_zero]
  rfl

/-- In complex coordinates both normal nonlinear force terms vanish identically.
The first pair is the literal balanced force used by the scalar action model. -/
theorem trineConstantTailDisplacement_complex (ε : ℝ) (input : Bool) (v : Fibre) (i : Fin 3) :
    trineArcComplexCoordinates (trineArcDisplacement ε (trineConstantAngle input, v)) i =
      if i = 0 then Complex.equivRealProdCLM.symm
        (balancedForce ε ((trineConstantAngle input, 0) + (K v).1)) else 0 := by
  rw [trineArcComplexCoordinates_apply, trineConstantTailDisplacement_coordinates]
  fin_cases i <;> simp

/-- The principal part in all three physical complex coordinates is multiplication by `i`. -/
theorem trineConstantTailPrincipal_complex (v : Fibre) (i : Fin 3) :
    trineArcComplexCoordinates (trineArcPrincipal v) i =
      Complex.I * trineArcComplexCoordinates v i := by
  fin_cases i <;> apply Complex.ext <;>
    simp [trineArcComplexCoordinates_apply, Complex.mul_re, Complex.mul_im]

/-- The full nonlinear model splits into one balanced scalar equation and two
homogeneous scalar Cauchy--Riemann equations, before any weighted membership. -/
theorem trineConstantTailModelResidual_complex (input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (L : Point →L[ℝ] Fibre) (w : Point) (i : Fin 3) :
    trineArcComplexCoordinates (trineConstantTailModelResidual input ε ξ L w) i =
      trineArcComplexCoordinates (L (1, 0)) i +
        Complex.I * trineArcComplexCoordinates (L (0, 1)) i +
        (if i = 0 then Complex.equivRealProdCLM.symm
          (balancedForce ε ((trineConstantAngle input, 0) + (K (ξ w)).1)) else 0) := by
  simp only [trineConstantTailModelResidual, map_add, Pi.add_apply,
    trineConstantTailPrincipal_complex, trineConstantTailDisplacement_complex]

/-- The three physical complex-block horizontal energies, read as real pairs. -/
def trineConstantTailBlockDensity (L : Point →L[ℝ] Fibre) (i : Fin 3) : ℝ :=
  let a := K (L (1, 0))
  if i = 0 then a.1.1 ^ 2 + a.1.2 ^ 2
    else if i = 1 then a.2.1.1 ^ 2 + a.2.1.2 ^ 2
    else a.2.2.1 ^ 2 + a.2.2.2 ^ 2

/-- The six-square horizontal energy in the actual native coordinate chart. -/
def trineConstantTailHorizontalDensity (L : Point →L[ℝ] Fibre) : ℝ :=
  let a := K (L (1, 0))
  a.1.1 ^ 2 + a.1.2 ^ 2 + a.2.1.1 ^ 2 + a.2.1.2 ^ 2 +
    a.2.2.1 ^ 2 + a.2.2.2 ^ 2

theorem trineConstantTailBlockDensity_nonneg (L : Point →L[ℝ] Fibre) (i : Fin 3) :
    0 ≤ trineConstantTailBlockDensity L i := by
  fin_cases i <;> simp [trineConstantTailBlockDensity] <;> positivity

theorem sum_trineConstantTailBlockDensity (L : Point →L[ℝ] Fibre) :
    ∑ i : Fin 3, trineConstantTailBlockDensity L i = trineConstantTailHorizontalDensity L := by
  simp [Fin.sum_univ_succ, trineConstantTailBlockDensity, trineConstantTailHorizontalDensity]
  ring

/-- Each real-pair block energy is exactly the squared norm of its physical
complex coordinate derivative. -/
theorem trineConstantTailBlockDensity_eq_normSq (L : Point →L[ℝ] Fibre) (i : Fin 3) :
    trineConstantTailBlockDensity L i =
      Complex.normSq (trineArcComplexCoordinates (L (1, 0)) i) := by
  fin_cases i <;>
    simp [trineConstantTailBlockDensity, trineArcComplexCoordinates_apply,
      Complex.normSq_apply, pow_two]

theorem trineConstantTailHorizontalDensity_eq_sum_normSq (L : Point →L[ℝ] Fibre) :
    trineConstantTailHorizontalDensity L =
      ∑ i : Fin 3, Complex.normSq (trineArcComplexCoordinates (L (1, 0)) i) := by
  rw [← sum_trineConstantTailBlockDensity]
  exact Finset.sum_congr rfl (fun i _ ↦ trineConstantTailBlockDensity_eq_normSq L i)

theorem trineConstantTailHorizontalDensity_eq_sum_norm_sq (L : Point →L[ℝ] Fibre) :
    trineConstantTailHorizontalDensity L =
      ∑ i : Fin 3, ‖trineArcComplexCoordinates (L (1, 0)) i‖ ^ 2 := by
  simpa only [Complex.normSq_eq_norm_sq] using trineConstantTailHorizontalDensity_eq_sum_normSq L

theorem trineConstantTailBlockDensity_le (L : Point →L[ℝ] Fibre) (i : Fin 3) :
    trineConstantTailBlockDensity L i ≤ trineConstantTailHorizontalDensity L := by
  rw [← sum_trineConstantTailBlockDensity]
  exact Finset.single_le_sum (fun j _ ↦ trineConstantTailBlockDensity_nonneg L j) (Finset.mem_univ i)

/-- The ordinary geometric energy density for an arbitrary finite-coordinate map. -/
def trineConstantTailOrdinaryDensity (B : StripData trineProductForm)
    (u : Point → TrineProduct) (w : Point) : ℝ :=
  trineProductForm.eval₂ (u w) (mfderiv IP I₃ u w (1, 0))
    (mfderiv IP I₃ u w (0, 1) -
      trineProductForm.hamiltonianVectorField (fun p ↦ B.hamiltonian (w.2, p)) (u w))

/-- The continuation geometric energy density for an arbitrary finite-coordinate map. -/
def trineConstantTailContinuationDensity (A : ContinuationData trineProductForm)
    (u : Point → TrineProduct) (w : Point) : ℝ :=
  trineProductForm.eval₂ (u w) (mfderiv IP I₃ u w (1, 0))
    (mfderiv IP I₃ u w (0, 1) -
      trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p)) (u w))

theorem trineConstantTailOrdinaryDensity_congr (B : StripData trineProductForm)
    {u v : Point → TrineProduct} {w : Point} (h : u =ᶠ[𝓝 w] v) :
    trineConstantTailOrdinaryDensity B u w = trineConstantTailOrdinaryDensity B v w := by
  have hD (a : Point) : (mfderiv IP I₃ u w a : Fibre) = (mfderiv IP I₃ v w a : Fibre) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IP) (I' := I₃)) a
  let F : TrineProduct → Fibre → Fibre → ℝ := fun p ds dt ↦
    trineProductForm.eval₂ p (show TangentSpace I₃ p from ds)
      (show TangentSpace I₃ p from Sub.sub (α := Fibre) dt
        (show Fibre from trineProductForm.hamiltonianVectorField (fun q ↦ B.hamiltonian (w.2, q)) p))
  change F (u w) (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)) =
    F (v w) (mfderiv IP I₃ v w (1, 0)) (mfderiv IP I₃ v w (0, 1))
  exact (congrArg (fun p ↦ F p (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)))
    h.eq_of_nhds).trans (congrArg₂ (F (v w)) (hD (1, 0)) (hD (0, 1)))

theorem trineConstantTailContinuationDensity_congr (A : ContinuationData trineProductForm)
    {u v : Point → TrineProduct} {w : Point} (h : u =ᶠ[𝓝 w] v) :
    trineConstantTailContinuationDensity A u w = trineConstantTailContinuationDensity A v w := by
  have hD (a : Point) : (mfderiv IP I₃ u w a : Fibre) = (mfderiv IP I₃ v w a : Fibre) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := IP) (I' := I₃)) a
  let F : TrineProduct → Fibre → Fibre → ℝ := fun p ds dt ↦
    trineProductForm.eval₂ p (show TangentSpace I₃ p from ds)
      (show TangentSpace I₃ p from Sub.sub (α := Fibre) dt
        (show Fibre from trineProductForm.hamiltonianVectorField (fun q ↦ A.hamiltonian (w, q)) p))
  change F (u w) (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)) =
    F (v w) (mfderiv IP I₃ v w (1, 0)) (mfderiv IP I₃ v w (0, 1))
  exact (congrArg (fun p ↦ F p (mfderiv IP I₃ u w (1, 0)) (mfderiv IP I₃ u w (0, 1)))
    h.eq_of_nhds).trans (congrArg₂ (F (v w)) (hD (1, 0)) (hD (0, 1)))

/-- Pointwise energy transport for an arbitrary differentiable coordinate map. -/
theorem trineConstantTail_density (other input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre)
    (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false)) :
    trineConstantTailOrdinaryDensity (globalData ε) (trineConstantTailMap other input ξ) w =
      area (K (L (1, 0)))
        (K (L (0, 1)) - balancedVector ε (trineConstantTranslation input (ξ w))) := by
  let Φ := trineArcChart other false
  let u : Point → Space := fun w' ↦ trineConstantTranslation input (ξ w')
  have hu : u w ∈ Φ.source :=
    trineConstantTranslation_mem_chart other input (ball_subset_closedBall hball)
  let z := trineArcChartReadback other false (u w) hu
  have hz := trineArcChart_readback_spec other false (u w) hu
  have hMapAt : trineConstantTailMap other input ξ w = circleMap other z :=
    trineArcChart_apply_coe other false z
  have hu' : HasFDerivAt u (trineArcCoordinates.toContinuousLinearMap.comp L) w :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt.comp w hξ).const_add _
  have hφ := Φ.mdifferentiableAt (by simp) hu
  have hDerivative (a : Point) :
      mfderiv IP I₃ (trineConstantTailMap other input ξ) w a =
        mfderiv IS I₃ (circleMap other) z (K (L a)) := by
    change mfderiv IP I₃ ((Φ : Space → TrineProduct) ∘ u) w a = _
    rw [mfderiv_comp_apply w hφ hu'.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hu'.fderiv]
    exact DFunLike.congr_fun (trineArcChart_mfderiv_coe other false z) _
  unfold trineConstantTailOrdinaryDensity
  rw [hDerivative, hDerivative, hMapAt]
  exact globalData_circleMap_density other ε w.2 z hz.2.2 (K (L (1, 0))) (K (L (0, 1)))

/-- The model PDE identifies the geometric energy with all six nonnegative
horizontal squares. No finite-energy or weighted-membership hypothesis is used. -/
theorem trineConstantTail_density_eq_horizontal (other input : Bool) (ε : ℝ)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre)
    (hξ : HasFDerivAt ξ L w)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (heq : trineConstantTailModelResidual input ε ξ L w = 0) :
    trineConstantTailOrdinaryDensity (globalData ε) (trineConstantTailMap other input ξ) w =
      trineConstantTailHorizontalDensity L := by
  rw [trineConstantTail_density other input ε ξ w L hξ hball]
  have hbalanced : K (L (1, 0)) + fullLinearJ
      (K (L (0, 1)) - balancedVector ε (trineConstantTranslation input (ξ w))) = 0 := by
    have h := congrArg K heq
    change K (L (1, 0) + trineArcPrincipal (L (0, 1)) +
      trineArcDisplacement ε (trineConstantAngle input, ξ w)) = K 0 at h
    rw [map_zero, trineConstant_displacement_residual] at h
    exact h
  exact balanced_area_eq_sum_squares _ _ hbalanced

/-- The actual density of an arbitrary native strip equals the six-square
horizontal coordinate density wherever the chart holds locally. -/
theorem trineConstantTail_strip_density (other input : Bool) (ε : ℝ)
    {a b : HamiltonianChord (globalData ε) globalTrine globalEquators}
    (u : Strip (globalData ε) a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ) :
    stripDensity (globalData ε) u.map w = trineConstantTailHorizontalDensity L := by
  have heq := trineConstantTail_strip_equation other input ε u ξ w L hξ hw hball hmap
  change trineConstantTailOrdinaryDensity (globalData ε) (stripMap u.map) w = _
  rw [trineConstantTailOrdinaryDensity_congr (globalData ε) hmap]
  exact trineConstantTail_density_eq_horizontal other input ε ξ w L hξ hball heq

/-- Fixed-local continuation also has the same six-square energy density;
per-block finite-energy bounds therefore follow by positivity. -/
theorem trineConstantTail_continuation_density (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    {lower upper : ChordInterval → Set TrineProduct} {a b : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ) :
    continuationDensity A u.map w = trineConstantTailHorizontalDensity L := by
  have heq := trineConstantTail_continuation_equation other input ε δ hδ A hA u ξ w L hξ hw hball hmap
  change trineConstantTailContinuationDensity A (stripMap u.map) w = _
  rw [trineConstantTailContinuationDensity_congr A hmap]
  have hH := hA.1 w (ξ w) hball
  change trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
    (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w) at hH
  have hdensity : trineConstantTailContinuationDensity A (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryDensity (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailContinuationDensity trineConstantTailOrdinaryDensity
    rw [hH]
  exact hdensity.trans (trineConstantTail_density_eq_horizontal other input ε ξ w L hξ hball heq)


/-- Pointwise local coefficients give the actual density identity for every
prescribed ordinary strip, without requiring the datum to be globally modeled. -/
theorem trineConstantTail_strip_density_of_coefficients (other input : Bool) (ε : ℝ)
    (B : StripData trineProductForm)
    {a b : HamiltonianChord B globalTrine globalEquators} (u : Strip B a b)
    (ξ : Point → Fibre) (w : Point) (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ)
    (hH : trineProductForm.hamiltonianVectorField (fun p ↦ B.hamiltonian (w.2, p))
      (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w))
    (hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
      B.complexStructure.tangentEndomorphism (w.2, trineConstantTailMap other input ξ w) v =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, trineConstantTailMap other input ξ w) v) :
    stripDensity B u.map w = trineConstantTailHorizontalDensity L := by
  have heq := trineConstantTail_strip_equation_of_coefficients
    other input ε B u ξ w L hξ hw hball hmap hH hJ
  change trineConstantTailOrdinaryDensity B (stripMap u.map) w = _
  rw [trineConstantTailOrdinaryDensity_congr B hmap]
  have hdensity : trineConstantTailOrdinaryDensity B (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryDensity (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailOrdinaryDensity
    rw [hH]
  exact hdensity.trans (trineConstantTail_density_eq_horizontal other input ε ξ w L hξ hball heq)

/-- The density statement for a cylindrical continuation tail only prescribes
coefficients at that tail point; the compact continuation region is unrestricted. -/
theorem trineConstantTail_continuation_density_of_coefficients (other input : Bool) (ε : ℝ)
    (A : ContinuationData trineProductForm)
    {lower upper : ChordInterval → Set TrineProduct} {a b : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper a b) (ξ : Point → Fibre) (w : Point)
    (L : Point →L[ℝ] Fibre) (hξ : HasFDerivAt ξ L w)
    (hw : w ∈ Floer.openStrip)
    (hball : ξ w ∈ ball (0 : Fibre) (trineArcRadius other false))
    (hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ)
    (hH : trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
      (trineConstantTailMap other input ξ w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w))
    (hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
      A.complexStructure.tangentEndomorphism (w, trineConstantTailMap other input ξ w) v =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, trineConstantTailMap other input ξ w) v) :
    continuationDensity A u.map w = trineConstantTailHorizontalDensity L := by
  have heq := trineConstantTail_continuation_equation_of_coefficients
    other input ε A u ξ w L hξ hw hball hmap hH hJ
  change trineConstantTailContinuationDensity A (stripMap u.map) w = _
  rw [trineConstantTailContinuationDensity_congr A hmap]
  have hdensity : trineConstantTailContinuationDensity A (trineConstantTailMap other input ξ) w =
      trineConstantTailOrdinaryDensity (globalData ε) (trineConstantTailMap other input ξ) w := by
    unfold trineConstantTailContinuationDensity trineConstantTailOrdinaryDensity
    rw [hH]
  exact hdensity.trans (trineConstantTail_density_eq_horizontal other input ε ξ w L hξ hball heq)


/-- The two horizontal boundary lines have zero planar volume. Consequently a
continuous nonnegative scalar block dominated by the actual finite-energy
density in the strip interior is integrable on the full closed transverse tail.
The horizontal set may be either a right or a left half-line. -/
theorem integrableOn_trineConstantTail_block_of_domination
    {S : Set ℝ} (hS : MeasurableSet S) {e d : Point → ℝ}
    (he : ContinuousOn e (S ×ˢ Icc (0 : ℝ) 1))
    (hnonneg : ∀ w ∈ S ×ˢ Icc (0 : ℝ) 1, 0 ≤ e w)
    (hbound : ∀ w ∈ S ×ˢ Ioo (0 : ℝ) 1, e w ≤ d w)
    (hd : IntegrableOn d Floer.openStrip) :
    IntegrableOn e (S ×ˢ Icc (0 : ℝ) 1) := by
  let O := S ×ˢ Ioo (0 : ℝ) 1
  let Q := S ×ˢ Icc (0 : ℝ) 1
  have hO : MeasurableSet O := hS.prod measurableSet_Ioo
  have hsub : O ⊆ Q := prod_mono le_rfl Ioo_subset_Icc_self
  have hvol : (volume : Measure Point).restrict O = volume.restrict Q := by
    rw [Measure.volume_eq_prod]
    change (volume.prod volume).restrict (S ×ˢ Ioo (0 : ℝ) 1) = _
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc]
  have hdO : IntegrableOn d O := hd.mono_set (fun _ hw ↦ hw.2)
  have heO : AEStronglyMeasurable e ((volume : Measure Point).restrict O) :=
    (he.mono hsub).aestronglyMeasurable hO
  have hdom : ∀ᵐ w ∂(volume : Measure Point).restrict O, ‖e w‖ ≤ d w :=
    ae_restrict_of_forall_mem hO (fun w hw ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w (hsub hw))]
      exact hbound w hw)
  have hi : Integrable e ((volume : Measure Point).restrict O) := hdO.mono' heO hdom
  change Integrable e ((volume : Measure Point).restrict Q)
  rw [← hvol]
  exact hi

end JainFirst.Pairwise.TrineAmbient
