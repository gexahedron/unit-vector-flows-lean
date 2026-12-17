module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwisePrincipal
public import JainFirst.NativeInterface.V2.Data
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import all TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-! A true selected edge condition gives a Lagrangian plane for the
pointwise physical form in the same frame. The statement deliberately
does not require a compact brane: the moving lower comparison tracks
are noncompact. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

omit [IsManifold I ∞ M] in
theorem braneTangentAt_embedding_iff_mem_tangent
    (b : BraneData I M) (hinj : Injective b.embedding) (p : b.carrier)
    (v : TangentSpace I (b.embedding p)) :
    b.TangentAt (b.embedding p) v ↔ v ∈ b.tangent p := by
  constructor
  · rintro ⟨q,hq,hv⟩
    have hqp : q = p := hinj hq
    subst q
    obtain ⟨w,hw,hv⟩ := hv
    have hEq : w = v := hv
    exact hEq ▸ hw
  · intro hv
    exact ⟨p,rfl, v, hv, rfl⟩

theorem isLagrangian_of_retainedBraneTrace
    (hω : form.IsNondegenerate) (b : BraneData I M) (p : b.carrier)
    (hLag : hω.IsLagrangianEmbedding b.model b.embedding)
    (e : TangentSpace I (b.embedding p) ≃L[ℝ] E)
    (P : Submodule ℝ E)
    (hP : ∀ v, e v ∈ P ↔ b.TangentAt (b.embedding p) v) :
    ((hω.symplecticFormAt (b.embedding p)).transport e.toLinearEquiv).IsLagrangian P := by
  have hL : (hω.symplecticFormAt (b.embedding p)).IsLagrangian (b.tangent p) :=
    SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hLag.isLagrangianMap p
  have hE : (b.tangent p).map e.toLinearEquiv.toLinearMap = P := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hP w).2 ((braneTangentAt_embedding_iff_mem_tangent b hLag.isEmbedding.injective p w).2 hw)
    · intro hv
      have hw : e (e.symm v) ∈ P := (e.apply_symm_apply v).symm ▸ hv
      have h := (hP (e.symm v)).1 hw
      exact ⟨e.symm v, (braneTangentAt_embedding_iff_mem_tangent b hLag.isEmbedding.injective p _).1 h,
        e.apply_symm_apply v⟩
  rw [← hE]
  exact hL.map_transport (e := e.toLinearEquiv)


local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem continuationActualForm_trace_of_selectedSide
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (hω : form.IsNondegenerate)
    (b : BraneData I M) (hLag : hω.IsLagrangianEmbedding b.model b.embedding)
    (upper : Bool) (s : ℝ)
    (hAt : stripMap (S.map 0) (s, if upper = true then (1 : ℝ) else 0) ∈ b.support)
    (hTrace : ∀ v, S.frame 0 (s, if upper = true then (1 : ℝ) else 0) v ∈ planes upper s ↔
      b.TangentAt (stripMap (S.map 0) (s, if upper = true then (1 : ℝ) else 0)) v) :
    (continuationActualForm S hω (s, if upper = true then 1 else 0)).IsLagrangian (planes upper s) := by
  classical
  let z : ℝ × ℝ := (s, if upper = true then (1 : ℝ) else 0)
  let a := (stripParameter z.1, chordParameter z.2)
  let h0 : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hc : stripMap (S.map 0) z = S.tube (z,0) :=
    (S.map_zero a).trans (S.compactTube_pullback z 0)
  have hVal : S.compactValues 0 a = 0 := S.valueTube.map_zero_eq_tube a
  let f (x : E) : E ≃L[ℝ] E :=
    if h : x ∈ ball 0 S.radius then S.tube_frame z x h else ContinuousLinearEquiv.refl ℝ E
  have hF (x : E) (hx : x ∈ ball 0 S.radius) : f x = S.tube_frame z x hx := by
    simp only [f,dite_eq_left hx]
  have hE : (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 h0 := by
    change (ContinuousLinearEquiv.refl ℝ E).trans
      (S.tube_frame z (S.compactValues 0 a) (S.compactValues_ball 0 a)) = _
    rw [← hF _ (S.compactValues_ball 0 a),hVal,hF _ h0]
    ext v
    rfl
  obtain ⟨p,hp⟩ := hAt
  have hpp : b.embedding p = S.tube (z,0) := hp.trans hc
  let e (y : M) : TangentSpace I y ≃L[ℝ] E :=
    (tangentSpaceCast I y (S.tube (z,0))).trans (S.tube_frame z 0 h0)
  have he (v : E) : e (b.embedding p) v = S.frame 0 z v := by
    exact congrArg (fun A : E ≃L[ℝ] E ↦ A v) hE.symm
  have hEp (v : E) : e (b.embedding p) v ∈ planes upper s ↔ b.TangentAt (b.embedding p) v := by
    have H := hTrace v
    change (S.frame 0 z v ∈ planes upper s ↔ b.TangentAt (stripMap (S.map 0) z) v) at H
    exact (congrArg (fun w : E ↦ w ∈ planes upper s) (he v)).to_iff.trans
      (H.trans (congrArg (fun y : M ↦ b.TangentAt y (show E from v)) hp.symm).to_iff)
  have H := isLagrangian_of_retainedBraneTrace hω b p hLag (e (b.embedding p)) (planes upper s) hEp
  change ((hω.symplecticFormAt (S.tube (z,0))).transport (e (S.tube (z,0))).toLinearEquiv).IsLagrangian
    (planes upper s)
  exact (congrArg (fun y : M ↦ ((hω.symplecticFormAt y).transport (e y).toLinearEquiv).IsLagrangian
    (planes upper s)) hpp).mp H

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
