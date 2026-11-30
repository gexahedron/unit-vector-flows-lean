module

public import JainFirst.NativeInterface.V2.AffineCenteredPartition
import all JainFirst.NativeInterface.Coherence

/-! Global partition blends have literal finite smooth signed extensions
on the actual harmonic chart patches. -/

open Function Set
open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.AffineCenteredPartition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {O ι κ : Type} {n : ℕ} {X : Fin (n+1) → O} {U : κ → Set (AffineCenteredCornerSpace X)}
  {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given genuine local signed coefficient representatives on the cover,
the partition blend has a smooth signed representative near every cone
point. The set `S` allows derivatives relative to the coefficient domain. -/
theorem blend_signed_germ (P : AffineCenteredPartition ι U)
    (F : κ → AffineCenteredCornerSpace X → V → E)
    (A : AffineCenteredChart X) (p : A.ParameterCone) (z : V)
    (S : Set (SewingParameters A.tree.edges A.tree.bodyCount × V))
    (hLocal : ∀ i, A.intoCornerSpace p ∈ U i →
      ∃ (W : Set (SewingParameters A.tree.edges A.tree.bodyCount × V))
        (f : SewingParameters A.tree.edges A.tree.bodyCount × V → E),
        IsOpen W ∧ (p.val,z) ∈ W ∧ ContDiffOn ℝ ∞ f (W ∩ S) ∧
          ∀ (q : A.ParameterCone) (y : V), (q.val,y) ∈ W ∩ S →
            f (q.val,y) = F i (A.intoCornerSpace q) y) :
    ∃ (W : Set (SewingParameters A.tree.edges A.tree.bodyCount × V))
      (f : SewingParameters A.tree.edges A.tree.bodyCount × V → E),
      IsOpen W ∧ (p.val,z) ∈ W ∧ ContDiffOn ℝ ∞ f (W ∩ S) ∧
        ∀ (q : A.ParameterCone) (y : V), (q.val,y) ∈ W ∩ S →
          f (q.val,y) =
            ∑ᶠ i, P.weight i (A.intoCornerSpace q) • F (P.coverIndex i) (A.intoCornerSpace q) y := by
  classical
  obtain ⟨G⟩ := P.signedGerm A p
  let J := G.active
  have hU (i : ↥J) : A.intoCornerSpace p ∈ U (P.coverIndex i.val) :=
    P.subordinate _ (G.active_mem_tsupport i.val i.property)
  choose W f hOpen hPoint hSmooth hAgree using fun i : ↥J ↦ hLocal (P.coverIndex i.val) (hU i)
  let W' := (Prod.fst ⁻¹' G.region) ∩ ⋂ i, W i
  have hW' : IsOpen W' :=
    (G.open_region.preimage continuous_fst).inter (isOpen_iInter_of_finite hOpen)
  have hP' : (p.val,z) ∈ W' := ⟨G.mem_region,mem_iInter.2 hPoint⟩
  let g (i : ι) : SewingParameters A.tree.edges A.tree.bodyCount × V → E :=
    if hi : i ∈ J then f ⟨i,hi⟩ else fun _ ↦ 0
  let H (y : SewingParameters A.tree.edges A.tree.bodyCount × V) :=
    ∑ i ∈ J, G.extension i y.1 • g i y
  refine ⟨W',H,hW',hP',?_,?_⟩
  · have hFirst : MapsTo Prod.fst (W' ∩ S) G.region := fun _ hy ↦ hy.1.1
    apply ContDiffOn.sum
    intro i hi
    have hRestrict : W' ∩ S ⊆ W ⟨i,hi⟩ ∩ S :=
      fun _ hy ↦ ⟨mem_iInter.1 hy.1.2 _,hy.2⟩
    have hG : ContDiffOn ℝ ∞ (g i) (W' ∩ S) := by
      rw [show g i = f ⟨i,hi⟩ from dite_eq_left hi]
      exact (hSmooth ⟨i,hi⟩).mono hRestrict
    exact ((G.smooth i).comp contDiff_fst.contDiffOn hFirst).smul hG
  · intro q y hq
    have hIn : q.val ∈ G.region := hq.1.1
    have hFin :
        support (fun i ↦ P.weight i (A.intoCornerSpace q) • F (P.coverIndex i) (A.intoCornerSpace q) y) ⊆
          (J : Set ι) := by
      intro i hi
      by_contra hj
      have hZ : P.weight i (A.intoCornerSpace q) = 0 :=
        (G.restrict q hIn i).symm.trans (G.inactive i hj q.val hIn)
      apply hi
      change P.weight i (A.intoCornerSpace q) • F (P.coverIndex i) (A.intoCornerSpace q) y = 0
      rw [hZ,zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hFin]
    apply Finset.sum_congr rfl
    intro i hi
    have hR : (q.val,y) ∈ W ⟨i,hi⟩ ∩ S := ⟨mem_iInter.1 hq.1.2 _,hq.2⟩
    rw [G.restrict q hIn i,show g i = f ⟨i,hi⟩ from dite_eq_left hi,hAgree ⟨i,hi⟩ q y hR]

end JainFirst.NativeInterface.V2.AffineCenteredPartition
