module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualMass
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualMass

/-! Uniform mass comparison in the converse direction: small area of
the actual gauged graph bounds the original native density plus the
literal source area. A charged graph ball transfers in the opposite
direction by the already proved local graph upper estimate. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

theorem exists_local_native_area_le_gauged_graph
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M)) (hf : form.IsNondegenerate)
    (D : ContinuationData form) (Ω : SmoothTwoForm IG (R2 × M)) (U : Opens (R2 × M))
    (hU : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hKU : G.symm '' (A ×ˢ K) ⊆ U) :
    ∃ C > 0, ∀ {v : R2 → M} {z : R2},
      MDifferentiableAt IR I v z → LocalContinuationEquation D v z → z ∈ A → v z ∈ K →
      1 + localContinuationDensity D v z ≤ C *
        Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun q ↦ G.symm (q,v q)) z := by
  let Jg := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let F := nativeReferenceGraphForm form
  let Jr := referencePhysicalGraphACS D
  let Fg : SmoothTwoForm IG (R2 × M) := SmoothForm.mpullback G G.contMDiff F
  let Jrg := SmoothAlmostComplexStructure.pullback G Jr
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JgU := restrictGraphStructure Jg U
  let FU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Fg
  let JrU := restrictGraphStructure Jrg U
  let Kg := G.symm '' (A ×ˢ K)
  let KU : Set U := Subtype.val ⁻¹' Kg
  have hKg : IsCompact Kg := (hA.prod hK).image G.symm.contMDiff.continuous
  have hKUc : IsCompact KU := by
    have hImg : (Subtype.val : U → R2 × M) '' KU = Kg := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩; exact hp
      · intro hx
        exact ⟨⟨x,hKU hx⟩,hx,rfl⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.2 (hImg ▸ hKg)
  have hJU : SmoothTwoForm.Tames ΩU JgU := restrictGraphStructure_tame U hU
  obtain ⟨C,hC,hDom⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle ΩU JgU) (continuous_form_pairing_on_tangentBundle FU JrU)
    (tangent_form_pairing_homogeneous ΩU JgU) (tangent_form_pairing_homogeneous FU JrU)
    (SmoothTwoForm.tames_iff.1 hJU) hKUc
  refine ⟨C,hC,?_⟩
  intro v z hv hEq hz hzK
  let g : R2 → R2 × M := fun q ↦ (q,v q)
  let w := G.symm ∘ g
  have hg : MDifferentiableAt IR IG g z := mdifferentiableAt_id.prodMk hv
  have hw : MDifferentiableAt IR IG w z :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp z hg
  have hgRec : G ∘ w = g := funext fun _ ↦ G.apply_symm_apply _
  have hD := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  rw [hgRec] at hD
  have hgP (a : R2) : mfderiv IR IG g z a = (a,mfderiv IR I v z a) := by
    change mfderiv IR IG (fun q ↦ (id q,v q)) z a = _
    erw [mfderiv_prodMk mdifferentiableAt_id hv,mfderiv_id]
    rfl
  have hwK : w z ∈ Kg := ⟨g z,⟨hz,hzK⟩,rfl⟩
  let x : U := ⟨w z,hKU hwK⟩
  let a := mfderiv IR IG w z (1,0)
  let L := Manifold.tangentSpaceOpenEquiv (I := IG) x
  let b := L.symm a
  have hL : L b = a := L.apply_symm_apply _
  have hDom' := hDom x (show x ∈ KU from hwK) b
  change FU.eval₂ x b (JrU x b) ≤ C * ΩU.eval₂ x b (JgU x b) at hDom'
  have hLower : 1 + localContinuationDensity D v z = FU.eval₂ x b (JrU x b) := by
    rw [open_graph_pairing_eq Fg Jrg U x b]
    change _ = Fg.eval₂ (w z) (L b) (Jrg (w z) (L b))
    rw [hL]
    let d := mfderiv IG IG G (w z)
    have hd : d a = mfderiv IR IG g z (1,0) :=
      (DFunLike.congr_fun hD (show TangentSpace IR z from (1,0))).symm
    have hGa : G (w z) = g z := congrFun hgRec z
    have hh := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jr (w z) a
    change d (Jrg (w z) a) = Jr (G (w z)) (d a) at hh
    rw [show Fg = _ from rfl,SmoothForm.eval₂_mpullback]
    change _ = F.eval₂ (G (w z)) (d a) (d (Jrg (w z) a))
    rw [hh,hd,hGa,nativeReferenceGraphForm_pairing D,hgP,localContinuationDensity,hEq]
    norm_num [g]
  have hUpper : ΩU.eval₂ x b (JgU x b) =
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z := by
    rw [open_graph_pairing_eq Ω Jg U x b]
    change Ω.eval₂ (w z) (L b) (Jg (w z) (L b)) = _
    rw [hL,SmoothTwoForm.floerEnergyDensity_zero,stdComplexLineReal_eq,stdComplexLineImag_eq]
    have hc := local_gauged_graph_equation G hf hv hEq
    rw [isComplexLinearMap_stdComplexLine_iff] at hc
    simp only [ContinuousLinearMap.coe_coe,SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      stdComplexLineReal_eq,stdComplexLineImag_eq] at hc
    erw [hc]
    rfl
  exact hLower.trans_le (hDom'.trans_eq (congrArg (C*·) hUpper))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_local_native_area_le_gauged_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_local_native_area_le_gauged_graph
