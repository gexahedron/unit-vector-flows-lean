module

public import JainFirst.Floer.RoundTrineDiscSmoothGraph
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearizationTrine

/-!
# The same actual pointwise tube realizes the completed round-disc graph

One uniform finite fibre inverse and the smooth nonlinear Sobolev inverse
are built from the very same trine flattening. Their values agree on the
entire closed source, for every completed state in a genuine open
neighbourhood. Nothing is proved only on a formal smooth dense core.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every weak graph coordinate in a completely realized round-trine chart is
the actual continuous map from the same smooth physical finite fibre inverse.
The exact chart membership and near-centre bounds are part of the conclusion. -/
theorem exists_roundTrineDiscPhysicalGraphChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup) :
    ∃ (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i)
      (boundaryMapSet hq (triangleChartLagrangian i))) (r : ℝ) (t : ℂ × V → TrineProduct)
      (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0 ∧
      (∀ ξ ∈ e.source, roundTrineDiscFlattenedGraph hq i (e ξ).val = ξ.val) ∧
      0 < r ∧ ContMDiffOn 𝓘(ℝ, ℂ × V) triangleModel ∞ t (closedDisc ×ˢ ball (0 : V) r) ∧
      (∀ z ∈ closedDisc, InjOn (fun s : V ↦ t (z, s)) (ball 0 r)) ∧
      (∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p)) ∧
      ContDiffOn ℝ ∞ d.symm d.target ∧
      (∀ z ∈ closedDisc, ∀ s ∈ ball (0 : V) r, (z, s) ∈ d.target ∧
        t (z, s) = (trineRotatedAffineChart i g).symm
          (triangleDiscCoordinates i z + (d.symm (z, s)).2)) ∧
      ∀ ξ ∈ e.source, ∀ z : K,
        let s := representativeL hq ξ.val z
        s ∈ ball (0 : V) r ∧
        t (z, s) ∈ (trineRotatedAffineChart i g).source ∧
        trineRotatedAffineChart i g (t (z, s)) = representativeL hq (e ξ).val z := by
  obtain ⟨e, he₀, he, heC, heD, heFlat⟩ := exists_roundTrineDiscSmoothBoundaryChart hq i
  obtain ⟨d, T, r, hr, _, hT, hB, hS, hd, hdC⟩ := exists_roundTrineDiscFlatteningInverse i
  let ψ := trineRotatedAffineChart i g
  let b := triangleDiscCoordinates i
  let t (p : ℂ × V) := ψ.symm (b p.1 + (d.symm p).2)
  have hψ (x : V) : x ∈ ψ.target := by rw [trineRotatedAffineChart_target]; exact mem_univ _
  have htgt (z : ℂ) (hz : z ∈ closedDisc) (v : V) (hv : v ∈ ball 0 r) : (z, v) ∈ d.target :=
    hB ⟨hT hz, hv⟩
  have htDiff : ContMDiffOn 𝓘(ℝ, ℂ × V) triangleModel ∞ t (closedDisc ×ˢ ball (0 : V) r) := by
    have hb : ContDiff ℝ ∞ b := (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ
    have hSS : closedDisc ×ˢ ball (0 : V) r ⊆ d.target := fun _ hp ↦ htgt _ hp.1 _ hp.2
    have hC : ContDiffOn ℝ ∞ (fun p : ℂ × V ↦ b p.1 + (d.symm p).2)
        (closedDisc ×ˢ ball (0 : V) r) :=
      (hb.comp contDiff_fst).contDiffOn.add ((hdC.mono hSS).snd)
    exact ψ.symm.contMDiffOn.comp hC.contMDiffOn (fun _ _ ↦ hψ _)
  have htInj (z : ℂ) (hz : z ∈ closedDisc) : InjOn (fun s : V ↦ t (z, s)) (ball 0 r) := by
    intro v hv w hw heq
    have hf (p : ℂ × V) (hp : p ∈ d.target) : (d.symm p).1 = p.1 := by
      have hh := d.right_inv hp
      rw [hd] at hh
      have hl := congrArg (fun q : ℂ × V ↦ q.1) hh
      exact hl
    have heq₂ : (d.symm (z, v)).2 = (d.symm (z, w)).2 := by
      have h := congrArg (fun x : TrineProduct ↦ ψ x) heq
      apply add_left_cancel (a := b z)
      change ψ (ψ.symm (b z + (d.symm (z, v)).2)) = ψ (ψ.symm (b z + (d.symm (z, w)).2)) at h
      exact (ψ.right_inv (hψ (b z + (d.symm (z, v)).2))).symm.trans
        (h.trans (ψ.right_inv (hψ (b z + (d.symm (z, w)).2))))
    have heq₁ : (d.symm (z, v)).1 = (d.symm (z, w)).1 :=
      (hf _ (htgt _ hz _ hv)).trans (hf _ (htgt _ hz _ hw)).symm
    exact congrArg Prod.snd (d.symm.injOn (htgt _ hz _ hv) (htgt _ hz _ hw) (Prod.ext heq₁ heq₂))
  obtain ⟨S, B, _, hBopen, hKS, hB₀, hSB⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1) isCompact_singleton d.open_source hS
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.1 (hBopen.mem_nhds (hB₀ (mem_singleton (0 : V))))
  let X := RoundTrineDiscWeakGraph hq i
  let a := triangleBoundaryDisc hq i
  let p (ξ : X) := representativeL hq ((e ξ).val - a.val)
  let v (ξ : X) := representativeL hq ξ.val
  let U₀ := e.source ∩ {ξ : X | ‖p ξ‖ < ρ}
  let U := U₀ ∩ {ξ : X | ‖v ξ‖ < r}
  have hp : ContinuousOn p e.source := (representativeL hq).continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn e.continuousOn).sub continuousOn_const)
  have hv : Continuous v := (representativeL hq).continuous.comp continuous_subtype_val
  have hU₀ : IsOpen U₀ := hp.norm.isOpen_inter_preimage e.open_source (isOpen_Iio (a := ρ))
  have hU : IsOpen U := hU₀.inter (isOpen_lt hv.norm continuous_const)
  have h₀ : (0 : X) ∈ U := by
    have hp₀ : p 0 = 0 := by simp [p, he, a]
    have hv₀ : v 0 = 0 := by simp [v]
    refine ⟨⟨he₀, ?_⟩, ?_⟩
    · change ‖p 0‖ < ρ
      rw [hp₀, norm_zero]
      exact hρ
    · change ‖v 0‖ < r
      rw [hv₀, norm_zero]
      exact hr
  let k := e.restrOpen U hU
  have hk₀ : (0 : X) ∈ k.source := ⟨he₀, h₀⟩
  refine ⟨k, r, t, d, hk₀, he, heC.mono inter_subset_left, heD,
    (fun ξ hξ ↦ heFlat ξ hξ.1), hr, htDiff, htInj, hd, hdC, (fun z hz s hs ↦ ⟨htgt z hz s hs, rfl⟩), ?_⟩
  intro ξ hξ z
  have hx : ξ ∈ e.source := hξ.1
  have hx' : ξ ∈ U := hξ.2
  have hpB : p ξ z ∈ ball (0 : V) ρ :=
    mem_ball_zero_iff.2 ((p ξ).norm_coe_le_norm z |>.trans_lt hx'.1.2)
  have hvB : v ξ z ∈ ball (0 : V) r :=
    mem_ball_zero_iff.2 ((v ξ).norm_coe_le_norm z |>.trans_lt hx'.2)
  have hsrc : ((z : ℂ), p ξ z) ∈ d.source := hSB ⟨hKS z.property, hBall hpB⟩
  have hpval : p ξ z = representativeL hq (e ξ).val z - triangleDiscCoordinates i z := by
    unfold p
    rw [map_sub, ContinuousMap.sub_apply]
    change representativeL hq (e ξ).val z - representativeL hq (triangleDiscSobolev i) z = _
    rw [representativeL_triangleDiscSobolev]
  have hFn : roundTrineDiscFlattening i (z, p ξ z) = v ξ z := by
    have hh := DFunLike.congr_fun (congrArg (representativeL hq) (heFlat ξ hx)) z
    rw [representativeL_roundTrineDiscFlattenedGraph] at hh
    rw [hpval]
    exact hh
  have heq : d.symm ((z : ℂ), v ξ z) = ((z : ℂ), p ξ z) := by
    have hl := d.left_inv hsrc
    rwa [hd, hFn] at hl
  have hpos : b z + p ξ z = representativeL hq (e ξ).val z := by
    rw [hpval]
    change triangleDiscCoordinates i z + (representativeL hq (e ξ).val z -
      triangleDiscCoordinates i z) = _
    abel
  change v ξ z ∈ ball (0 : V) r ∧ t (z, v ξ z) ∈ ψ.source ∧
    ψ (t (z, v ξ z)) = representativeL hq (e ξ).val z
  refine ⟨hvB, ψ.map_target (hψ _), ?_⟩
  change ψ (ψ.symm (b z + (d.symm ((z : ℂ), v ξ z)).2)) = _
  refine (ψ.right_inv (hψ (b z + (d.symm ((z : ℂ), v ξ z)).2))).trans ?_
  rw [heq]
  exact hpos

end JainFirst.PaperFaithful.Pearl2
