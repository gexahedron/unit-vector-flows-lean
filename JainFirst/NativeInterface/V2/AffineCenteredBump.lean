module

public import JainFirst.NativeInterface.V2.AffineCenteredSignedOverlap
public import JainFirst.NativeInterface.V2.AffineCenteredCornerTopology
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Algebra.Support

/-! Compactly supported smooth bumps on the actual harmonic corner quotient. -/

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {O : Type} {n : ℕ} {X : Fin (n+1) → O}

/-- A finite-dimensional ambient smooth bump on one actual chart cone. -/
structure AffineCenteredBump (X : Fin (n+1) → O) where
  chart : AffineCenteredChart X
  center : chart.ParameterCone
  bump : ContDiffBump center.val

namespace AffineCenteredBump

variable (b : AffineCenteredBump X)

/-- Pull back the bump on the embedded cone and extend it by zero. -/
def eval (x : AffineCenteredCornerSpace X) : ℝ := by
  classical
  exact if h : x ∈ range b.chart.intoCornerSpace then b.bump h.choose.val else 0

theorem eval_chart (p : b.chart.ParameterCone) :
    b.eval (b.chart.intoCornerSpace p) = b.bump p.val := by
  classical
  let h : b.chart.intoCornerSpace p ∈ range b.chart.intoCornerSpace := mem_range_self p
  unfold eval
  rw [dite_eq_left h]
  have hp : h.choose = p := b.chart.intoCornerSpace_isOpenEmbedding.injective h.choose_spec
  rw [hp]

theorem eval_nonneg (x : AffineCenteredCornerSpace X) : 0 ≤ b.eval x := by
  classical
  unfold eval
  split
  · exact b.bump.nonneg
  · exact le_rfl

theorem eval_center : b.eval (b.chart.intoCornerSpace b.center) = 1 := by
  rw [b.eval_chart]
  exact b.bump.one_of_mem_closedBall (mem_closedBall_self b.bump.rIn_pos.le)

def closedBallImage : Set (AffineCenteredCornerSpace X) :=
  b.chart.intoCornerSpace '' {p : b.chart.ParameterCone | p.val ∈ closedBall b.center.val b.bump.rOut}

theorem isCompact_closedBallImage : IsCompact b.closedBallImage := by
  have hCl := b.chart.isClosed_parameterCone.isClosedEmbedding_subtypeVal
  exact (hCl.isCompact_preimage (isCompact_closedBall _ _)).image
    b.chart.intoCornerSpace_isOpenEmbedding.continuous

theorem support_eval :
    support b.eval =
      b.chart.intoCornerSpace '' {p : b.chart.ParameterCone | p.val ∈ ball b.center.val b.bump.rOut} := by
  ext x
  classical
  by_cases hx : x ∈ range b.chart.intoCornerSpace
  · obtain ⟨p,rfl⟩ := hx
    constructor
    · intro h
      have hB : p.val ∈ support b.bump := by
        change b.bump p.val ≠ 0
        exact b.eval_chart p ▸ h
      rw [b.bump.support_eq] at hB
      exact ⟨p,hB,rfl⟩
    · rintro ⟨r,hr,hEq⟩
      have hR : r = p := b.chart.intoCornerSpace_isOpenEmbedding.injective hEq
      subst r
      have hB : p.val ∈ support b.bump := by
        rw [b.bump.support_eq]
        exact hr
      change b.eval (b.chart.intoCornerSpace p) ≠ 0
      rw [b.eval_chart]
      exact hB
  · constructor
    · intro h
      have hz : b.eval x = 0 := by unfold eval; rw [dite_eq_right hx]
      exact (h hz).elim
    · rintro ⟨p,_,rfl⟩
      exact (hx (mem_range_self p)).elim

theorem isOpen_support_eval : IsOpen (support b.eval) := by
  rw [b.support_eval]
  exact b.chart.intoCornerSpace_isOpenEmbedding.isOpenMap _
    (continuous_subtype_val.isOpen_preimage _ isOpen_ball)

theorem tsupport_eval_subset_closedBallImage : tsupport b.eval ⊆ b.closedBallImage := by
  let := affineCenteredCornerSpace_t2 X
  apply closure_minimal _ b.isCompact_closedBallImage.isClosed
  rw [b.support_eval]
  exact image_mono fun _ hp ↦ ball_subset_closedBall hp

/-- Restrictions of one lifted bump to any cone have an actual smooth
nonnegative ambient germ. -/
theorem signedGerm (A : AffineCenteredChart X) (p : A.ParameterCone) :
    ∃ (g : SewingParameters A.tree.edges A.tree.bodyCount → ℝ)
      (W : Set (SewingParameters A.tree.edges A.tree.bodyCount)),
      IsOpen W ∧ p.val ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
        (∀ y ∈ W, 0 ≤ g y) ∧
        ∀ q : A.ParameterCone, q.val ∈ W → g q.val = b.eval (A.intoCornerSpace q) := by
  by_cases hx : A.intoCornerSpace p ∈ range b.chart.intoCornerSpace
  · obtain ⟨s,hs⟩ := hx
    obtain ⟨f,W,hW,hp,hf,_,hQ⟩ := A.signedTransitionAt b.chart p s hs.symm
    refine ⟨b.bump ∘ f,W,hW,hp,b.bump.contDiff.comp_contDiffOn hf,fun _ _ ↦ b.bump.nonneg,?_⟩
    intro q hq
    obtain ⟨r,hr,hEq⟩ := hQ q hq
    rw [hEq,b.eval_chart r,hr]
    rfl
  · let := affineCenteredCornerSpace_t2 X
    have hU : IsOpen (A.intoCornerSpace ⁻¹' b.closedBallImageᶜ) :=
      b.isCompact_closedBallImage.isClosed.isOpen_compl.preimage A.intoCornerSpace_isOpenEmbedding.continuous
    obtain ⟨W,hW,hEq⟩ := isOpen_induced_iff.mp hU
    have hp : p.val ∈ W := by
      apply (Set.ext_iff.mp hEq p).mpr
      exact fun ⟨r,_,hr⟩ ↦ hx ⟨r,hr⟩
    refine ⟨fun _ ↦ 0,W,hW,hp,contDiffOn_const,fun _ _ ↦ le_rfl,?_⟩
    intro q hq
    symm
    by_contra hz
    exact ((Set.ext_iff.mp hEq q).mp hq)
      (b.tsupport_eval_subset_closedBallImage (subset_closure (show A.intoCornerSpace q ∈ support b.eval from hz)))

/-- An ambient chart bump can be supported in any open neighborhood. -/
theorem exists_subordinate (x : AffineCenteredCornerSpace X) (U : Set (AffineCenteredCornerSpace X))
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ b : AffineCenteredBump X, x ∈ support b.eval ∧ tsupport b.eval ⊆ U := by
  have hQ : IsQuotientMap (affineCenteredCornerProj X) := isQuotientMap_quotient_mk'
  obtain ⟨⟨A,p⟩,rfl⟩ := hQ.surjective x
  have hPre := hU.preimage A.intoCornerSpace_isOpenEmbedding.continuous
  obtain ⟨W,hW,hE⟩ := isOpen_induced_iff.mp hPre
  have hp : p.val ∈ W := (Set.ext_iff.mp hE p).mpr hx
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.1 hW p.val hp
  let b : AffineCenteredBump X := ⟨A,p,⟨r/4,r/2,by positivity,by linarith⟩⟩
  refine ⟨b,?_ ,b.tsupport_eval_subset_closedBallImage.trans ?_⟩
  · change b.eval (A.intoCornerSpace p) ≠ 0
    have he : b.eval (A.intoCornerSpace p) = 1 := b.eval_center
    rw [he]
    exact one_ne_zero
  · rintro _ ⟨q,hq,rfl⟩
    apply (Set.ext_iff.mp hE q).mp
    apply hBall
    exact (mem_closedBall.mp hq).trans_lt (by change r/2 < r; linarith)

theorem support_basis (x : AffineCenteredCornerSpace X) (U : Set (AffineCenteredCornerSpace X))
    (hU : U ∈ 𝓝 x) :
    (𝓝 x).HasBasis (fun b : AffineCenteredBump X ↦ x ∈ support b.eval ∧ tsupport b.eval ⊆ U)
      (fun b ↦ support b.eval) := by
  rw [Filter.hasBasis_iff]
  intro V
  constructor
  · intro hV
    obtain ⟨W,hsub,hW,hx⟩ := mem_nhds_iff.1 (inter_mem hU hV)
    obtain ⟨b,hBx,hB⟩ := exists_subordinate x W hW hx
    refine ⟨b,⟨hBx,hB.trans (hsub.trans inter_subset_left)⟩,?_⟩
    exact subset_closure.trans (hB.trans (hsub.trans inter_subset_right))
  · rintro ⟨b,hB,hSub⟩
    exact mem_of_superset (b.isOpen_support_eval.mem_nhds hB.1) hSub

end AffineCenteredBump
end JainFirst.NativeInterface.V2
