module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import JainFirst.TrineLagrangian
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lift the actual trine boundary evaluation to the embedded brane

The curved evaluation is lifted through the smooth embedding of the trine
and written in its own extended chart. The affine trace factors through
this literal chart. Surjectivity of the affine derivative on the
given kernel and equality of the two three-dimensional model ranks
then give surjectivity of the actual lifted derivative there.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Module Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 165000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane
local notation "Mₜ" => (Fin 3 → ℝ)
local notation "Iₜ" => 𝓘(ℝ, Mₜ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- At a true curved boundary map, the specified affine first-mark trace
being onto on `ker A` implies that the derivative of the literal lifted
`extChartAt` evaluation is onto there. Neither the lifted map nor its
differentiability is an assumption. -/
theorem exists_roundTrineDiscLiftedEvaluation_of_affine_onto
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 3) (g : TriangleRotationGroup) {U : Set X} (hU : IsOpen U) (h0 : 0 ∈ U)
    (m : X → TrineProduct)
    (hm : ContMDiffOn 𝓘(ℝ, X) triangleModel ∞ m U)
    (hLevel : MapsTo m U triangle) (hSource : MapsTo m U (trineRotatedAffineChart i g).source)
    (S : Submodule ℝ X) (A : S →L[ℝ] Y) (Q : S →L[ℝ] R)
    (hQ : HasFDerivAt (fun x : S ↦ markedBoundaryReadout i
      (trineRotatedAffineChart i g (m x.val) - triangleDiscCoordinates i 1)) Q 0)
    (hOnto : ∀ a : R, ∃ x : S, A x = 0 ∧ Q x = a) :
    ∃ (U' : Set X) (y : TrineLevel) (eval : S → Mₜ),
      IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ U ∧ y.val = m 0 ∧ eval 0 = 0 ∧
      (∀ x : S, x.val ∈ U' → ∃ z : TrineLevel,
        z.val = m x.val ∧ z ∈ (extChartAt Iₜ y).source ∧
          eval x = extChartAt Iₜ y z - extChartAt Iₜ y y) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ a : Mₜ, ∃ x : S, A x = 0 ∧ fderiv ℝ eval 0 x = a := by
  classical
  let ψ := trineRotatedAffineChart i g
  let y : TrineLevel := ⟨m 0, hLevel h0⟩
  let ι : TrineLevel → TrineProduct := Subtype.val
  let F (x : X) : TrineLevel := if hx : x ∈ U then ⟨m x, hLevel hx⟩ else y
  let χ := extChartAt Iₜ y
  have hFVal : EqOn (ι ∘ F) m U := by
    intro x hx
    simp only [F, ι, Function.comp_apply, dite_eq_left hx]
  have hF0 : F 0 = y := Subtype.ext (hFVal h0)
  have hFCmp : ContMDiffOn 𝓘(ℝ, X) triangleModel ∞ (ι ∘ F) U := hm.congr hFVal
  have hFC : ContinuousOn F U :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 hFCmp.continuousOn
  have hImm : IsImmersion Iₜ triangleModel ∞ ι := isLagrangianEmbedding_trineLevel.isImmersion
  have hFS : ContMDiffAt 𝓘(ℝ, X) Iₜ ∞ F 0 :=
    (ContMDiffAt.iff_comp_isImmersionAt (hImm.isImmersionAt (F 0))).2
      ⟨hFC.continuousAt (hU.mem_nhds h0), (hFCmp 0 h0).contMDiffAt (hU.mem_nhds h0)⟩
  let U' := U ∩ F ⁻¹' χ.source
  have hU' : IsOpen U' := hFC.isOpen_inter_preimage hU (isOpen_extChartAt_source y)
  have hU'0 : 0 ∈ U' := ⟨h0, by
    change F 0 ∈ (extChartAt Iₜ y).source
    rw [hF0]
    exact mem_extChartAt_source y⟩
  let eval (x : S) : Mₜ := χ (F x.val) - χ y
  have hEval0 : eval 0 = 0 := by
    change χ (F 0) - χ y = 0
    rw [hF0, sub_self]
  have hΦ : ContMDiffAt 𝓘(ℝ, S) Iₜ ∞ (fun x : S ↦ F x.val) 0 :=
    hFS.comp 0 S.subtypeL.contDiff.contMDiff.contMDiffAt
  have hχ : ContMDiffAt Iₜ Iₜ ∞ χ (F 0) := by
    rw [hF0]
    exact contMDiffAt_extChartAt
  have hEval : ContDiffAt ℝ ∞ eval 0 :=
    ((contMDiffAt_iff_contDiffAt.1 (hχ.comp (0 : S) hΦ)).sub contDiffAt_const)
  let a := triangleDiscCoordinates i 1
  let B (r : Mₜ) : R := markedBoundaryReadout i (ψ (ι (χ.symm (r + χ y))) - a)
  have hχinv : ContMDiffAt Iₜ Iₜ ∞ χ.symm (χ y) :=
    (contMDiffWithinAt_extChartAt_symm_target_self y).contMDiffAt (extChartAt_target_mem_nhds y)
  have hAdd : ContMDiffAt Iₜ Iₜ ∞ (fun r : Mₜ ↦ r + χ y) 0 :=
    (contDiffAt_id.add contDiffAt_const).contMDiffAt
  have hLiftBack : ContMDiffAt Iₜ Iₜ ∞ (fun r : Mₜ ↦ χ.symm (r + χ y)) 0 := by
    apply ContMDiffAt.comp 0 _ hAdd
    rwa [zero_add]
  have hι : ContMDiffAt Iₜ triangleModel ∞ ι (χ.symm ((0 : Mₜ) + χ y)) := hImm.contMDiff.contMDiffAt
  have hψ0 : ι (χ.symm ((0 : Mₜ) + χ y)) ∈ ψ.source := by
    rw [zero_add, χ.left_inv (mem_extChartAt_source y)]
    exact hSource h0
  have hψ : ContMDiffAt triangleModel 𝓘(ℝ, V) ∞ ψ (ι (χ.symm ((0 : Mₜ) + χ y))) :=
    (ψ.contMDiffOn _ hψ0).contMDiffAt (ψ.open_source.mem_nhds hψ0)
  have hB : ContDiffAt ℝ ∞ B 0 := by
    have hc : ContDiffAt ℝ ∞ (fun r : Mₜ ↦ ψ (ι (χ.symm (r + χ y)))) 0 :=
      contMDiffAt_iff_contDiffAt.1 (hψ.comp 0 (hι.comp 0 hLiftBack))
    exact (markedBoundaryReadout i).contDiff.contDiffAt.comp 0 (hc.sub contDiffAt_const)
  have hNearby : ∀ᶠ x : S in 𝓝 0, x.val ∈ U' :=
    S.subtypeL.continuous.continuousAt.eventually (hU'.mem_nhds hU'0)
  have hEqual : (B ∘ eval) =ᶠ[𝓝 (0 : S)]
      (fun x : S ↦ markedBoundaryReadout i (ψ (m x.val) - a)) := by
    filter_upwards [hNearby] with x hx
    change markedBoundaryReadout i (ψ (ι (χ.symm ((χ (F x.val) - χ y) + χ y))) - a) = _
    rw [sub_add_cancel, χ.left_inv hx.2, show ι (F x.val) = m x.val from hFVal hx.1]
  let D := fderiv ℝ eval 0
  let L := fderiv ℝ B 0
  have hD : HasFDerivAt eval D 0 := (hEval.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt B L (eval 0) := by
    rw [hEval0]
    exact (hB.differentiableAt (by simp)).hasFDerivAt
  have hBL : HasFDerivAt (B ∘ eval) (L.comp D) 0 := hL.comp 0 hD
  have hFactor : L.comp D = Q := hBL.unique (hQ.congr_of_eventuallyEq hEqual)
  have hFactorApply (x : S) : L (D x) = Q x := DFunLike.congr_fun hFactor x
  have hLonto : Surjective L := by
    intro b
    obtain ⟨x, _, hx⟩ := hOnto b
    exact ⟨D x, (hFactorApply x).trans hx⟩
  let : FiniteDimensional ℝ R :=
    FiniteDimensional.of_injective splitPlaneRealCoordinates.toLinearMap splitPlaneRealCoordinates.injective
  have hDim : finrank ℝ Mₜ = finrank ℝ R := splitPlaneRealCoordinates.finrank_eq.symm
  have hInj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).2 hLonto
  refine ⟨U', y, eval, hU', hU'0, inter_subset_left, rfl, hEval0, ?_, hD, ?_⟩
  · intro x hx
    exact ⟨F x.val, hFVal hx.1, hx.2, rfl⟩
  · intro b
    obtain ⟨x, hx, hr⟩ := hOnto (L b)
    exact ⟨x, hx, hInj ((hFactorApply x).trans hr)⟩

end JainFirst.NativeInterface.V2
