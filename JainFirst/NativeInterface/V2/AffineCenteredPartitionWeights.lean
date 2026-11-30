module

public import JainFirst.NativeInterface.V2.AffineCenteredBump
public import Mathlib.Algebra.BigOperators.Finprod
import all JainFirst.NativeInterface.Coherence
import Mathlib.Algebra.BigOperators.Field

/-! Normalize an actual locally finite cover by harmonic corner bumps.
The partition has one finite smooth ambient realization near each
nonnegative cone point. -/

open Filter Function Set Topology
open scoped BigOperators ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {O ι κ : Type} {n : ℕ} {X : Fin (n+1) → O}

/-- A finite signed extension of partition weights on a neighborhood
of a point in one actual harmonic chart. -/
structure AffineCenteredPartitionGerm (weight : ι → AffineCenteredCornerSpace X → ℝ)
    (A : AffineCenteredChart X) (p : A.ParameterCone) where
  region : Set (SewingParameters A.tree.edges A.tree.bodyCount)
  open_region : IsOpen region
  mem_region : p.val ∈ region
  active : Finset ι
  active_mem_tsupport : ∀ i ∈ active, A.intoCornerSpace p ∈ tsupport (weight i)
  extension : ι → SewingParameters A.tree.edges A.tree.bodyCount → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (extension i) region
  nonnegative : ∀ i y, y ∈ region → 0 ≤ extension i y
  inactive : ∀ i, i ∉ active → ∀ y ∈ region, extension i y = 0
  sum_eq_one : ∀ y ∈ region, ∑ i ∈ active, extension i y = 1
  restrict : ∀ (q : A.ParameterCone), q.val ∈ region → ∀ i,
    extension i q.val = weight i (A.intoCornerSpace q)

/-- Smooth partition weights on the actual fixed-label corner space
subordinate to the prescribed open family. -/
structure AffineCenteredPartition (ι : Type) (U : κ → Set (AffineCenteredCornerSpace X)) where
  coverIndex : ι → κ
  weight : ι → AffineCenteredCornerSpace X → ℝ
  nonnegative : ∀ i x, 0 ≤ weight i x
  locallyFinite : LocallyFinite fun i ↦ tsupport (weight i)
  subordinate : ∀ i, tsupport (weight i) ⊆ U (coverIndex i)
  sum_eq_one : ∀ x, (∑ᶠ i, weight i x) = 1
  signedGerm : ∀ (A : AffineCenteredChart X) (p : A.ParameterCone),
    Nonempty (AffineCenteredPartitionGerm weight A p)

namespace AffineCenteredPartition

variable {U : κ → Set (AffineCenteredCornerSpace X)}

theorem weight_eq_zero_of_not_mem (P : AffineCenteredPartition ι U) (i : ι)
    {x : AffineCenteredCornerSpace X} (h : x ∉ U (P.coverIndex i)) : P.weight i x = 0 := by
  by_contra hx
  exact h (P.subordinate i (subset_closure (show x ∈ support (P.weight i) from hx)))

end AffineCenteredPartition

private def bumpTotal (b : ι → AffineCenteredBump X) (x : AffineCenteredCornerSpace X) : ℝ :=
  ∑ᶠ i, (b i).eval x

private def normalizedBump (b : ι → AffineCenteredBump X) (i : ι) (x : AffineCenteredCornerSpace X) : ℝ :=
  (b i).eval x / bumpTotal b x

private theorem bumpTotal_pos (b : ι → AffineCenteredBump X)
    (hF : LocallyFinite fun i ↦ support (b i).eval)
    (hC : (⋃ i, support (b i).eval) = univ) (x : AffineCenteredCornerSpace X) :
    0 < bumpTotal b x := by
  classical
  have hX : x ∈ ⋃ i, support (b i).eval := by rw [hC]; exact mem_univ x
  obtain ⟨j,hj⟩ := mem_iUnion.1 hX
  let J := (hF.point_finite x).toFinset
  have hJ : j ∈ J := (hF.point_finite x).mem_toFinset.2 hj
  have hSupport : support (fun i ↦ (b i).eval x) ⊆ (J : Set ι) :=
    fun _ hi ↦ (hF.point_finite x).mem_toFinset.2 hi
  have hPos : 0 < (b j).eval x := lt_of_le_of_ne ((b j).eval_nonneg x) (Ne.symm hj)
  unfold bumpTotal
  rw [finsum_eq_sum_of_support_subset _ hSupport]
  exact hPos.trans_le (Finset.single_le_sum (fun i _ ↦ (b i).eval_nonneg x) hJ)

private theorem normalizedBump_support (b : ι → AffineCenteredBump X)
    (hP : ∀ x, 0 < bumpTotal b x) (i : ι) :
    support (normalizedBump b i) = support (b i).eval := by
  ext x
  change (b i).eval x / bumpTotal b x ≠ 0 ↔ (b i).eval x ≠ 0
  rw [div_ne_zero_iff]
  exact ⟨And.left,fun h ↦ ⟨h,(hP x).ne'⟩⟩

private theorem normalizedBump_signedGerm (b : ι → AffineCenteredBump X)
    (hF : LocallyFinite fun i ↦ support (b i).eval)
    (hP : ∀ x, 0 < bumpTotal b x)
    (A : AffineCenteredChart X) (p : A.ParameterCone) :
    Nonempty (AffineCenteredPartitionGerm (normalizedBump b) A p) := by
  classical
  let x := A.intoCornerSpace p
  let N : Set (AffineCenteredCornerSpace X) :=
    {y | {i | y ∈ tsupport (b i).eval} ⊆ {i | x ∈ tsupport (b i).eval}}
  have hN : N ∈ 𝓝 x := hF.closure.eventually_subset (fun _ ↦ isClosed_closure) x
  obtain ⟨U,hUN,hU,hX⟩ := mem_nhds_iff.1 hN
  let hFin := hF.closure.point_finite x
  let J := hFin.toFinset
  have hPre := hU.preimage A.intoCornerSpace_isOpenEmbedding.continuous
  obtain ⟨V₀,hV₀,hUpre⟩ := isOpen_induced_iff.1 hPre
  have hp₀ : p.val ∈ V₀ := (Set.ext_iff.mp hUpre p).mpr hX
  have hSupport (q : A.ParameterCone) (hq : q.val ∈ V₀) :
      support (fun i ↦ (b i).eval (A.intoCornerSpace q)) ⊆ (J : Set ι) := by
    intro i hi
    have hAt : A.intoCornerSpace q ∈ N := hUN ((Set.ext_iff.mp hUpre q).mp hq)
    exact hFin.mem_toFinset.2 (hAt (subset_closure hi))
  choose f W hOpen hp hSmooth hNonneg hEq using fun i : ↥J ↦ (b i.val).signedGerm A p
  let V := V₀ ∩ ⋂ i, W i
  have hV : IsOpen V := hV₀.inter (isOpen_iInter_of_finite hOpen)
  have hpV : p.val ∈ V := ⟨hp₀,mem_iInter.2 hp⟩
  let g (i : ι) : SewingParameters A.tree.edges A.tree.bodyCount → ℝ :=
    if hi : i ∈ J then f ⟨i,hi⟩ else fun _ ↦ 0
  have hG (i : ι) : ContDiffOn ℝ ∞ (g i) V := by
    by_cases hi : i ∈ J
    · rw [show g i = f ⟨i,hi⟩ from dite_eq_left hi]
      exact (hSmooth ⟨i,hi⟩).mono fun _ hy ↦ mem_iInter.1 hy.2 _
    · rw [show g i = fun _ ↦ 0 from dite_eq_right hi]
      exact contDiffOn_const
  have hPos (i : ι) (y : SewingParameters A.tree.edges A.tree.bodyCount) (hy : y ∈ V) :
      0 ≤ g i y := by
    by_cases hi : i ∈ J
    · rw [show g i = f ⟨i,hi⟩ from dite_eq_left hi]
      exact hNonneg ⟨i,hi⟩ y (mem_iInter.1 hy.2 _)
    · rw [show g i = fun _ ↦ 0 from dite_eq_right hi]
  have hGval (q : A.ParameterCone) (hq : q.val ∈ V) (i : ι) :
      g i q.val = (b i).eval (A.intoCornerSpace q) := by
    by_cases hi : i ∈ J
    · rw [show g i = f ⟨i,hi⟩ from dite_eq_left hi]
      exact hEq ⟨i,hi⟩ q (mem_iInter.1 hq.2 _)
    · rw [show g i = fun _ ↦ 0 from dite_eq_right hi]
      symm
      by_contra he
      exact hi (hSupport q hq.1 he)
  let S (y : SewingParameters A.tree.edges A.tree.bodyCount) := ∑ i ∈ J, g i y
  have hS : ContDiffOn ℝ ∞ S V := ContDiffOn.sum fun i _ ↦ hG i
  have hSval (q : A.ParameterCone) (hq : q.val ∈ V) :
      S q.val = bumpTotal b (A.intoCornerSpace q) := by
    unfold bumpTotal
    rw [finsum_eq_sum_of_support_subset _ (hSupport q hq.1)]
    exact Finset.sum_congr rfl (fun i _ ↦ hGval q hq i)
  let V' := V ∩ S ⁻¹' Ioi (0 : ℝ)
  have hV' : IsOpen V' := hS.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have hp' : p.val ∈ V' := by
    refine ⟨hpV,?_⟩
    change 0 < S p.val
    rw [hSval p hpV]
    exact hP x
  refine ⟨{
    region := V'
    open_region := hV'
    mem_region := hp'
    active := J
    active_mem_tsupport := by
      intro i hi
      change A.intoCornerSpace p ∈ closure (support (normalizedBump b i))
      rw [normalizedBump_support b hP i]
      exact hFin.mem_toFinset.1 hi
    extension := fun i y ↦ g i y / S y
    smooth := fun i ↦ ((hG i).mono inter_subset_left).div (hS.mono inter_subset_left)
      (fun _ hy ↦ (show 0 < S _ from hy.2).ne')
    nonnegative := fun i y hy ↦ div_nonneg (hPos i y hy.1) (show 0 < S y from hy.2).le
    inactive := ?_
    sum_eq_one := ?_
    restrict := ?_ }⟩
  · intro i hi y _
    rw [show g i = fun _ ↦ 0 from dite_eq_right hi]
    exact zero_div _
  · intro y hy
    rw [← Finset.sum_div]
    exact div_self (show 0 < S y from hy.2).ne'
  · intro q hq i
    rw [hGval q hq.1 i,hSval q hq.1]
    rfl

/-- Normalize a locally finite covering family of actual chart bumps.
Subordination and the ambient signed partition identities are preserved. -/
def AffineCenteredPartition.ofBumps (U : κ → Set (AffineCenteredCornerSpace X))
    (j : ι → κ) (b : ι → AffineCenteredBump X)
    (hF : LocallyFinite fun i ↦ support (b i).eval)
    (hC : (⋃ i, support (b i).eval) = univ)
    (hU : ∀ i, tsupport (b i).eval ⊆ U (j i)) : AffineCenteredPartition ι U where
  coverIndex := j
  weight := normalizedBump b
  nonnegative i x := div_nonneg ((b i).eval_nonneg x) (bumpTotal_pos b hF hC x).le
  locallyFinite := by
    have hE : (fun i : ι ↦ tsupport (normalizedBump b i)) =
        (fun i : ι ↦ closure (support (b i).eval)) :=
      funext fun i ↦ congrArg closure (normalizedBump_support b (bumpTotal_pos b hF hC) i)
    rw [hE]
    exact hF.closure
  subordinate i := by
    change closure (support (normalizedBump b i)) ⊆ U (j i)
    rw [normalizedBump_support b (bumpTotal_pos b hF hC) i]
    exact hU i
  sum_eq_one x := by
    simp only [normalizedBump,div_eq_mul_inv]
    rw [← finsum_mul]
    exact mul_inv_cancel₀ (bumpTotal_pos b hF hC x).ne'
  signedGerm := normalizedBump_signedGerm b hF (bumpTotal_pos b hF hC)

end JainFirst.NativeInterface.V2
