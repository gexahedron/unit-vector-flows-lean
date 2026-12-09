module

public import JainFirst.Floer.ConsecutiveBlockSeedCovectorModels
public import JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
public import JainFirst.Floer.ConsecutiveBlockCoreCovectorPullback
import all JainFirst.Floer.ConsecutiveBlockInteriorHamiltonian
import all JainFirst.Floer.ConsecutiveBlockSeedCovectorModels
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorPullback
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockBodySupport

/-! Exact readback of the arity seed by an actual pointed-disc gauge. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {A M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k m n : ℕ}

set_option maxHeartbeats 1800000 in
/-- The projective model is the literal pullback of the extra covector in an affine frame. -/
theorem projectiveBlockSeedCovector_eq_pullback (ℓ : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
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
    (blockSeedHamiltonian ℓ η parent (g.toFun z) x).comp (fderivWithin ℝ g.toFun closedDisc z) =
      projectiveBlockSeedCovector ℓ η e u F (r,z) x := by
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
      blockSeedSelector ℓ (finiteCoordinate parent) B *
      blockExteriorWeight (finiteCoordinate parent) B (outputHalfPlaneCoordinate parent (g.toFun z)) *
        blockCoreBump (blockCoreDomainCoordinate parent B (g.toFun z)) =
        blockSeedSelector ℓ coords B * blockBodyWeight coords B (F (r,z)) := by
    simp only [blockCoreDomainCoordinate,blockBodyWeight,hY,hAt,blockExteriorWeight_affine _ _ _ ha,
      blockCoreCoordinate_affine _ _ _ ha,blockSeedSelector_affine ℓ B _ ha,mul_assoc]
  have hβ (B : ConsecutiveMarkBlock m) :
      projectiveBlockSeedSelector ℓ (e B) (u r) * projectiveBlockBodyWeight (u r) (e B) (F (r,z)) =
        blockSeedSelector ℓ coords (e B) * blockBodyWeight coords (e B) (F (r,z)) := by
    rw [hU,projectiveBlockSeedSelector_real,projectiveBlockBodyWeight_real coords _ _ hx]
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
  simp only [blockSeedHamiltonian,projectiveBlockSeedCovector,ContinuousLinearMap.comp_apply,
    smul_apply,sum_apply,smul_eq_mul,hχ,hWeight,hβ]
  congr 1
  let fv (B : ConsecutiveMarkBlock n) := (blockSeedSelector ℓ coords B * blockBodyWeight coords B (F (r,z))) *
    (η (blockCoreDomainCoordinate parent B (g.toFun z)) x)
      (fderiv ℝ (blockCoreDomainCoordinate parent B) (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z v))
  let s := Finset.univ.filter (fun B : ConsecutiveMarkBlock m ↦ B.first ≠ B.last)
  calc
    _ = ∑ B ∈ s.map e, fv B := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun B _ hB ↦ by simp only [fv,hBody B hB,mul_zero,zero_mul])
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro B _
      have h := congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T v) (hTerm B)
      simp only [ContinuousLinearMap.comp_apply] at h
      exact congrArg (fun a ↦ (blockSeedSelector ℓ coords (e B) * blockBodyWeight coords (e B) (F (r,z))) * a) h

end JainFirst.NativeInterface.V2
