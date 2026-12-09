module

public import JainFirst.Pairwise.TrineSpatialResidualChordLinearizedFlow
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
public import JainFirst.Analysis.SpatialChartMixedDifferential
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The genuine physical readout of the chord Hessian

The radial ambient extension gives exactly the native preferred-chart
Hamiltonian linearization on tangent directions at a rest point.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "I_F" => 𝓘(ℝ, Fibre)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)
local notation "hω" => (SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm)

private def chordInclChart (a : TrineProduct) : Fibre → Ambient :=
  trineSpatialInclusion ∘ (extChartAt I₃ a).symm

private def chordChartVector (D : StripData trineProductForm) (t : ℝ) (a : TrineProduct) :
    Fibre → Fibre :=
  VectorField.mpullbackWithin I_F I₃ (extChartAt I₃ a).symm
    (chordVectorField D t) (range I₃)

private theorem contDiffAt_chordInclChart (a : TrineProduct) (z : Fibre)
    (hz : z ∈ (extChartAt I₃ a).target) : ContDiffAt ℝ ∞ (chordInclChart a) z := by
  let : ChartedSpace Fibre Fibre := chartedSpaceSelf Fibre
  have hn := (isOpen_extChartAt_target a).mem_nhds hz
  have hψ := (contMDiffOn_extChartAt_symm (I := I₃) (n := ∞) a z hz).contMDiffAt hn
  have h : ContMDiffAt I_F Iₐ ∞ (chordInclChart a) z :=
    contMDiff_trineSpatialInclusion.contMDiffAt.comp z hψ
  exact h.contDiffAt

private theorem hasFDerivAt_chordInclChart (a : TrineProduct) (z : Fibre)
    (hz : z ∈ (extChartAt I₃ a).target) :
    HasFDerivAt (chordInclChart a)
      ((dι ((extChartAt I₃ a).symm z)).comp (mfderiv I_F I₃ (extChartAt I₃ a).symm z)) z := by
  let : ChartedSpace Fibre Fibre := chartedSpaceSelf Fibre
  have hn := (isOpen_extChartAt_target a).mem_nhds hz
  have hψ := ((contMDiffOn_extChartAt_symm (I := I₃) (n := ∞) a z hz).contMDiffAt hn).mdifferentiableAt (by simp)
  have hι := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp)
    (x := (extChartAt I₃ a).symm z)
  exact (hι.hasMFDerivAt.comp z hψ.hasMFDerivAt).hasFDerivAt

private theorem hasFDerivAt_chordInclChart_self (a : TrineProduct) :
    HasFDerivAt (chordInclChart a) (dι a) (extChartAt I₃ a a) := by
  let : ChartedSpace Fibre Fibre := chartedSpaceSelf Fibre
  let w := extChartAt I₃ a a
  let ψ := (extChartAt I₃ a).symm
  have ha : ψ w = a := (extChartAt I₃ a).left_inv (mem_extChartAt_source a)
  have h := hasFDerivAt_chordInclChart a w (mem_extChartAt_target a)
  have hId : mfderiv I_F I₃ ψ w = ContinuousLinearMap.id ℝ Fibre :=
    (hasMFDerivAt_extChartAt_symm_self (I := I₃) a).mfderiv
  rw [hId, ContinuousLinearMap.comp_id] at h
  let B (p : TrineProduct) : Fibre →L[ℝ] Ambient :=
    (dι p).comp (tangentSpaceCastModel I₃ p).symm.toContinuousLinearMap
  change HasFDerivAt (chordInclChart a) (B (ψ w)) w at h
  rw [congrArg B ha] at h
  exact h

private theorem chordInclChart_push_vector (D : StripData trineProductForm) (t : ℝ)
    (a : TrineProduct) (z : Fibre) (hz : z ∈ (extChartAt I₃ a).target) :
    trineSpatialAmbientHamiltonian D (t, chordInclChart a z) =
      fderiv ℝ (chordInclChart a) z (chordChartVector D t a z) := by
  let ψ := (extChartAt I₃ a).symm
  let K := mfderiv I_F I₃ ψ z
  have he : mfderivWithin I_F I₃ ψ (range I₃) z = K := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ]
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I₃) hz
  rw [he] at hi
  change trineSpatialAmbientHamiltonian D (t, trineSpatialInclusion (ψ z)) = _
  rw [trineSpatialAmbientHamiltonian_inclusion, (hasFDerivAt_chordInclChart a z hz).fderiv]
  change dι (ψ z) (chordVectorField D t (ψ z)) = dι (ψ z) (K (chordChartVector D t a z))
  have hv : chordChartVector D t a z = K.inverse (chordVectorField D t (ψ z)) := by
    unfold chordChartVector
    rw [VectorField.mpullbackWithin_apply, he]
  rw [hv, hi.self_apply_inverse]

private theorem hasFDerivAt_chordInclChart_product (D : StripData trineProductForm) (t : ℝ)
    (a : TrineProduct) (hX : chordVectorField D t a = 0) :
    HasFDerivAt (fun z : Fibre ↦ fderiv ℝ (chordInclChart a) z (chordChartVector D t a z))
      ((dι a).comp (trineSpatialChordHessian D t a)) (extChartAt I₃ a a) := by
  let w := extChartAt I₃ a a
  let V := chordChartVector D t a
  have hn := mem_extChartAt_target (I := I₃) a
  have hι := hasFDerivAt_chordInclChart_self a
  have hVi : MDifferentiableAt I₃ (I₃).tangent
      (fun p : TrineProduct ↦ (⟨p, chordVectorField D t p⟩ : TangentBundle I₃ TrineProduct)) a :=
    ((chordVectorField_smooth D hω).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have hV : DifferentiableAt ℝ V w := hVi.differentiableAt_mpullbackWithin_extChartAt_symm
  have hV₀ : V w = 0 :=
    (VectorField.mpullbackWithin_extChartAt_symm_self (I := I₃) (chordVectorField D t) a).trans hX
  have hPhi := ((contDiffAt_chordInclChart a w hn).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero
  have hh := hPhi.hasFDerivAt.clm_apply hV.hasFDerivAt
  have hEq : fderiv ℝ (chordInclChart a) w = (dι a : Fibre →L[ℝ] Ambient) := hι.fderiv
  have hL : (fderiv ℝ (chordInclChart a) w).comp (fderiv ℝ V w) +
      (fderiv ℝ (fderiv ℝ (chordInclChart a)) w).flip (V w) =
        (dι a : Fibre →L[ℝ] Ambient).comp (trineSpatialChordHessian D t a) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, hEq, hV₀, map_zero, add_zero]
    rfl
  rw [hL] at hh
  exact hh

/-- Differentiating the actual ambient Hamiltonian field in a physical
tangent direction reads exactly the preferred-chart linearization. -/
theorem trineSpatialAmbientHamiltonian_derivative_tangent
    (D : StripData trineProductForm) (t : ℝ) (a : TrineProduct)
    (hX : chordVectorField D t a = 0) (v : Fibre) :
    fderiv ℝ (fun y ↦ trineSpatialAmbientHamiltonian D (t, y)) (trineSpatialInclusion a) (dι a v) =
      dι a (trineSpatialChordHessian D t a v) := by
  let w := extChartAt I₃ a a
  let i := chordInclChart a
  let V := chordChartVector D t a
  let X := fun y : Ambient ↦ trineSpatialAmbientHamiltonian D (t, y)
  have hn := (isOpen_extChartAt_target (I := I₃) a).mem_nhds (mem_extChartAt_target (I := I₃) a)
  have ha : (extChartAt I₃ a).symm w = a := (extChartAt I₃ a).left_inv (mem_extChartAt_source a)
  have hY : i w = trineSpatialInclusion a := congrArg trineSpatialInclusion ha
  have hXd : DifferentiableAt ℝ X (i w) := by
    have hU : (t, i w) ∈ (univ : Set ℝ) ×ˢ (sphereProductAmbientOpen (Fin 3) : Set Ambient) := by
      rw [hY]
      exact ⟨mem_univ _, trineSpatialInclusion_mem_ambientOpen a⟩
    exact (((contDiffOn_trineSpatialAmbientHamiltonian D).contDiffAt
      ((isOpen_univ.prod (sphereProductAmbientOpen (Fin 3)).isOpen).mem_nhds hU)).differentiableAt
      (by simp)).comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have hg : X ∘ i =ᶠ[𝓝 w] fun z ↦ fderiv ℝ i z (V z) := by
    filter_upwards [hn] with z hz
    exact chordInclChart_push_vector D t a z hz
  have h₁ : HasFDerivAt (X ∘ i) ((fderiv ℝ X (i w)).comp (dι a)) w :=
    hXd.hasFDerivAt.comp w (hasFDerivAt_chordInclChart_self a)
  have h₂ : HasFDerivAt (X ∘ i) ((dι a).comp (trineSpatialChordHessian D t a)) w :=
    (hasFDerivAt_chordInclChart_product D t a hX).congr_of_eventuallyEq hg
  have hh := congrArg (fun M : Fibre →L[ℝ] Ambient ↦ M v) (h₁.unique h₂)
  change fderiv ℝ X (i w) (dι a v) = dι a (trineSpatialChordHessian D t a v) at hh
  rw [hY] at hh
  exact hh

end JainFirst.Pairwise.TrineAmbient
