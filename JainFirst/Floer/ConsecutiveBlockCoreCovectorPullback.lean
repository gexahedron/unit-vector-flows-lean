module

public import JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
public import JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockBodySupport

/-! Exact readback of the interior variation by an actual pointed-disc gauge. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {A M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k m n : ℕ}

private theorem coreCovector_pullback_of_eventuallyEq (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (d : PolygonDomain k) (g : DiscAutomorphism) {z : ℂ} (hz : z ∈ d.surface)
    {a b : ℂ → ℂ} (ha : DifferentiableAt ℝ a (g.toFun z)) (hb : DifferentiableAt ℝ b z)
    (h : (a ∘ g.toFun) =ᶠ[𝓝[d.surface] z] b) (x : M) :
    ((η (a (g.toFun z)) x).comp (fderiv ℝ a (g.toFun z))).comp (fderivWithin ℝ g.toFun closedDisc z) =
      (η (b z) x).comp (fderiv ℝ b z) := by
  have hg := (g.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono
    (show d.surface ⊆ closedDisc from fun _ hw ↦ hw.1)
  have hu := d.uniqueDiffOn_surface z hz
  have hDiff := h.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
  rw [(ha.hasFDerivAt.comp_hasFDerivWithinAt z hg).fderivWithin hu,
    hb.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu] at hDiff
  have hAt : a (g.toFun z) = b z := h.self_of_nhdsWithin hz
  rw [hAt,ContinuousLinearMap.comp_assoc,hDiff]

set_option maxHeartbeats 1800000 in
/-- The projective model is the literal pullback of the extra covector in an affine frame. -/
theorem projectiveBlockCoreCovector_eq_pullback (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n)
    (d : PolygonDomain k) (parent : PolygonDomain n) (g : DiscAutomorphism)
    {r : A} {z : ℂ} (hz : z ∈ d.surface) (hg : g.toFun z ∈ parent.surface)
    {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} (hF : ContDiffAt ℝ ∞ F (r,z))
    (coords : Fin n → ℝ) (hx : StrictMono coords) (hu : ∀ j, u r j = realBoundaryPoint (coords j))
    {a c : ℝ} (ha : 0 < a)
    (hFrame : (outputHalfPlaneCoordinate parent ∘ g.toFun) =ᶠ[𝓝[d.surface] z]
      fun t ↦ (a : ℂ) * F (r,t) + (c : ℂ))
    (hMark : ∀ j, finiteCoordinate parent j = a * coords j + c)
    (hAngular : ∀ B ∉ range e, blockMask coords B (F (r,z)) = 0)
    (hBody : ∀ B ∉ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map e,
      blockBodyWeight coords B (F (r,z)) = 0) (x : M) :
    (blockCoreHamiltonian η parent (g.toFun z) x).comp (fderivWithin ℝ g.toFun closedDisc z) =
      projectiveBlockCoreCovector η e u F (r,z) x := by
  have hAt : outputHalfPlaneCoordinate parent (g.toFun z) = (a : ℂ) * F (r,z) + (c : ℂ) :=
    hFrame.self_of_nhdsWithin hz
  have hY : finiteCoordinate parent = fun j ↦ a * coords j + c := funext hMark
  have hU : u r = fun j ↦ realBoundaryPoint (coords j) := funext hu
  have hNe (j : Fin n) : F (r,z) ≠ (coords j : ℂ) := by
    intro he
    apply outputHalfPlaneCoordinate_ne_mark parent hg j
    rw [hAt,he,hMark j,ofReal_add,ofReal_mul]
  have hχ : blockFreeWeight (finiteCoordinate parent) (outputHalfPlaneCoordinate parent (g.toFun z)) =
      projectiveBlockFreeWeight e (u r) (F (r,z)) := by
    rw [hY,hAt,blockFreeWeight_affine _ _ ha,hU,projectiveBlockFreeWeight_eq e coords _ hx hNe hAngular]
  have hWeight (B : ConsecutiveMarkBlock n) :
      blockExteriorWeight (finiteCoordinate parent) B (outputHalfPlaneCoordinate parent (g.toFun z)) *
        blockCoreBump (blockCoreDomainCoordinate parent B (g.toFun z)) = blockBodyWeight coords B (F (r,z)) := by
    simp only [blockCoreDomainCoordinate,blockBodyWeight,hY,hAt,blockExteriorWeight_affine _ _ _ ha,
      blockCoreCoordinate_affine _ _ _ ha]
  have hβ (B : ConsecutiveMarkBlock m) : projectiveBlockBodyWeight (u r) (e B) (F (r,z)) =
      blockBodyWeight coords (e B) (F (r,z)) := by
    rw [hU,projectiveBlockBodyWeight_real coords _ _ hx]
  have hSource : ContDiffAt ℝ ∞ (fun t ↦ F (r,t)) z :=
    hF.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hTerm (B : ConsecutiveMarkBlock m) :
      ((η (blockCoreDomainCoordinate parent (e B) (g.toFun z)) x).comp
        (fderiv ℝ (blockCoreDomainCoordinate parent (e B)) (g.toFun z))).comp
          (fderivWithin ℝ g.toFun closedDisc z) =
        coreSourceCovector η (fun q ↦ projectiveBlockCoreCoordinate (u q.1) (e B) (F q)) (r,z) x := by
    let a₀ := blockCoreDomainCoordinate parent (e B)
    let b₀ (t : ℂ) := blockCoreCoordinate coords (e B) (F (r,t))
    let p₀ (t : ℂ) := (coords,F (r,t))
    have hp₀ : ContDiffAt ℝ ∞ p₀ z := contDiffAt_const.prodMk hSource
    have hB : ContDiffAt ℝ ∞ b₀ z :=
      (blockCoreCoordinate_contDiffAt (e B) (p := p₀ z) hx).comp z hp₀
    have hE : (a₀ ∘ g.toFun) =ᶠ[𝓝[d.surface] z] b₀ := hFrame.mono (fun t ht ↦ by
      change outputHalfPlaneCoordinate parent (g.toFun t) = (a : ℂ) * F (r,t) + (c : ℂ) at ht
      change blockCoreCoordinate (finiteCoordinate parent) (e B)
        (outputHalfPlaneCoordinate parent (g.toFun t)) = blockCoreCoordinate coords (e B) (F (r,t))
      rw [hY,ht,blockCoreCoordinate_affine _ _ _ ha])
    have hEq : (fun t ↦ projectiveBlockCoreCoordinate (u r) (e B) (F (r,t))) = b₀ := by
      funext t
      rw [hU,projectiveBlockCoreCoordinate_real]
    have hEqAt : projectiveBlockCoreCoordinate (u r) (e B) (F (r,z)) = b₀ z := congrFun hEq z
    simp only [coreSourceCovector,hEqAt,hEq]
    exact coreCovector_pullback_of_eventuallyEq η d g hz
      ((blockCoreDomainCoordinate_contDiffAt parent (e B) hg).differentiableAt (by simp))
      (hB.differentiableAt (by simp)) hE x
  ext v
  simp only [blockCoreHamiltonian,projectiveBlockCoreCovector,ContinuousLinearMap.comp_apply,
    smul_apply,sum_apply,smul_eq_mul,hχ,hWeight,hβ]
  congr 1
  let fv (B : ConsecutiveMarkBlock n) := blockBodyWeight coords B (F (r,z)) *
    (η (blockCoreDomainCoordinate parent B (g.toFun z)) x)
      (fderiv ℝ (blockCoreDomainCoordinate parent B) (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z v))
  let s := Finset.univ.filter (fun B : ConsecutiveMarkBlock m ↦ B.first ≠ B.last)
  calc
    _ = ∑ B ∈ s.map e, fv B := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun B _ hB ↦ by simp only [fv,hBody B hB,zero_mul])
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro B _
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T v) (hTerm B)
      simp only [ContinuousLinearMap.comp_apply] at h
      exact congrArg (fun a ↦ blockBodyWeight coords (e B) (F (r,z)) * a) h

end JainFirst.NativeInterface.V2
