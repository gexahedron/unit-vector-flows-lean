module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergy
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy

/-!
# Graph area for a compact parameter family with fixed boundary

Compare the physical graph of any local solution with the original
density. The quadratic domination uses the parameter as a frozen
coordinate. No change of the target or of the two branes is needed.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopySmallEnergy

open Floer ContinuationHomotopySmallEnergy ContinuationChordEnds Pairwise.NativeRelativeContinuation ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "If" => ModelWithCorners.prod 𝓘(ℝ, R2) Ig

variable [FiniteDimensional ℝ E]

/-- Uniform domination on a compact physical family carrier. -/
theorem exists_physical_pairing_bound (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set ℝ} (hA : IsCompact A) {S : Set R2} (hS : IsCompact S)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ a ∈ A, ∀ p ∈ S ×ˢ K, ∀ v : TangentSpace Ig p,
      Ω.eval₂ p v (continuationPhysicalGraphACS hf (D.data a) p v) ≤
      C * ((v.1.1 ^ 2 + v.1.2 ^ 2) +
        form.eval₂ p.2 v.2 ((D.data a).complexStructure.tangentEndomorphism p v.2)) := by
  let Ωp : SmoothTwoForm If (R2 × (R2 × M)) := (graphPlaneForm 1 one_ne_zero).prod Ω
  let J := frozenFamilyStructure (physicalGraphFamily hf D)
  let Ap : Set R2 := (fun a : ℝ ↦ (a,0)) '' A
  have hAp : IsCompact Ap := hA.image (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC,hm⟩ := exists_uniform_family_quadratic_bound hf D Ωp J
    (hAp.prod (hS.prod hK))
  refine ⟨C,hC,?_⟩
  intro a ha p hp v
  have hp' : ((a,0),p) ∈ Ap ×ˢ (S ×ˢ K) := ⟨⟨a,ha,rfl⟩,hp⟩
  have h := hm ((a,0),p) hp' v
  have hJ : J ((a,0),p) (0,v) =
      (0,continuationPhysicalGraphACS hf (D.data a) p v) := by
    refine (frozenFamilyStructure_apply (physicalGraphFamily hf D)
      ((a,0),p) (0 : R2) v).trans ?_
    exact Prod.ext (Prod.ext neg_zero rfl) (physicalGraphFamily_apply hf D ((a,0),p) v)
  rw [hJ] at h
  change Ωp.eval₂ ((a,0),p) (0,v)
      (0,continuationPhysicalGraphACS hf (D.data a) p v) ≤ _ at h
  rw [graphProductForm_eval] at h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_add] at h
  exact h

/-- The uniform graph-area bound for a raw local solution. The constants
are chosen before the parameter and curve, and the density on the right is
exactly that of the original member of the given smooth continuation family. -/
theorem exists_physical_density_bound (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set ℝ} (hA : IsCompact A) {S : Set R2} (hS : IsCompact S)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ a ∈ A, ∀ (w : R2 → M) (z : R2),
      MDifferentiableAt Ib I w z → ContinuationEquationAt (D.data a) w z →
      z ∈ S → w z ∈ K →
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fixedPhysicalGraph w) z ≤
      C * (1 + continuationRawDensity (D.data a) w z) := by
  obtain ⟨C,hC,hm⟩ := exists_physical_pairing_bound hf D Ω hA hS hK
  refine ⟨C,hC,?_⟩
  intro a ha w z hw he hzS hwK
  let v := fixedPhysicalGraph w
  have hEq := raw_physical_graph_equation hf (D.data a) hw he
  rw [isComplexLinearMap_stdComplexLine_iff] at hEq
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hEq
  have hmb := hm a ha (v z) ⟨hzS,hwK⟩ (mfderiv Ib Ig v z (1,0))
  have hnative : continuationRawDensity (D.data a) w z =
      (form).eval₂ (w z) (mfderiv Ib I w z (1,0))
        ((D.data a).complexStructure.tangentEndomorphism (v z)
          (mfderiv Ib I w z (1,0))) :=
    continuationRawDensity_eq_tame_pairing (D.data a) he
  rw [SmoothTwoForm.floerEnergyDensity_zero, stdComplexLineReal_eq, stdComplexLineImag_eq]
  change Ω.eval₂ (v z) (mfderiv Ib Ig v z (1,0)) (mfderiv Ib Ig v z (0,1)) ≤ _
  erw [hEq]
  refine hmb.trans_eq ?_
  erw [fixedPhysicalGraph_mfderiv hw, ← hnative]
  norm_num

end JainFirst.Unconditional.CompactHomotopySmallEnergy
