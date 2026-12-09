module

public import JainFirst.Pairwise.BalancedNativeData
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Rescale
import TauCeti.Geometry.Manifold.Immersion.Differential

/-! The two fixed graph boundary labels are products of the true fibre
labels with the horizontal lines at the original source boundary times. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

def graphPlaneForm (C : ℝ) (hC : C ≠ 0) : SmoothTwoForm Ib R2 :=
  ((stdSymplecticForm (V := ℝ)).rescale C hC).constSmooth

theorem graphPlane_nondegenerate (C : ℝ) (hC : C ≠ 0) :
    (graphPlaneForm C hC).IsNondegenerate := by
  change (((stdSymplecticForm (V := ℝ)).rescale C hC).constSmooth).IsNondegenerate
  exact (SymplecticForm.isSymplectic_constSmooth _).isNondegenerate

def graphBoundaryLine (t : ℝ) (s : ℝ) : R2 := (s,t)

theorem graphBoundaryLine_range (t : ℝ) :
    range (graphBoundaryLine t) = {q : R2 | q.2 = t} := by
  ext q
  constructor
  · rintro ⟨s,rfl⟩
    rfl
  · intro hq
    exact ⟨q.1, Prod.ext rfl hq.symm⟩

theorem graphBoundaryLine_closed (t : ℝ) : IsClosed (range (graphBoundaryLine t)) := by
  rw [graphBoundaryLine_range]
  exact isClosed_eq continuous_snd continuous_const

theorem graphBoundaryLine_mfderiv (t s v : ℝ) :
    mfderiv 𝓘(ℝ) Ib (graphBoundaryLine t) s v = (v,0) := by
  rw [mfderiv_eq_fderiv]
  have h := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const t s)
  have h' : fderiv ℝ (graphBoundaryLine t) s =
      (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) := h.fderiv
  erw [h']
  rfl

theorem graphBoundaryLine_lagrangian (C : ℝ) (hC : C ≠ 0) (t : ℝ) :
    (graphPlane_nondegenerate C hC).IsLagrangianEmbedding 𝓘(ℝ) (graphBoundaryLine t) := by
  have hc : ContDiff ℝ ∞ (graphBoundaryLine t) := contDiff_id.prodMk contDiff_const
  have hIm : IsImmersion 𝓘(ℝ) Ib ∞ (graphBoundaryLine t) :=
    hc.contMDiff.isImmersion_of_injective_mfderiv (by simp) fun s u v h ↦ by
      have hu := congrArg Prod.fst h
      erw [graphBoundaryLine_mfderiv, graphBoundaryLine_mfderiv] at hu
      exact hu
  have hEmb : IsEmbedding (graphBoundaryLine t) := by
    have hleft : LeftInverse Prod.fst (graphBoundaryLine t) := fun _ ↦ rfl
    exact hleft.isEmbedding continuous_fst hc.continuous
  have hi : (graphPlane_nondegenerate C hC).IsIsotropicMap 𝓘(ℝ) (graphBoundaryLine t) := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
    intro s u v
    erw [graphBoundaryLine_mfderiv, graphBoundaryLine_mfderiv]
    rw [graphPlaneForm, SymplecticForm.constSmooth_apply,
      SymplecticForm.rescale_apply, stdSymplecticForm_apply]
    simp
  apply hi.isLagrangianEmbedding_of_finrank ⟨hIm, hEmb⟩
  simp [Module.finrank_prod]

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphBoundaryLine_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphBoundaryLine_lagrangian
