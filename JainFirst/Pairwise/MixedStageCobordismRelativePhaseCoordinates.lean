module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube

/-!
# Inverse readout on the same cylindrical tube used in the weighted chart

The genuine ambient matrix of the original strip projects its exact
nonlinear ambient tube onto the model fibre. The compact inverse
function theorem gives one smooth readback of small tube values. No
surjectivity or Sobolev coverage of nearby maps is used here.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

local instance mixedStageCobordismRelativePhaseCoordinateCLMFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional

/-- On one uniform small fibre ball, a smooth ambient observation recovers
the exact displacement in this same physical tube. Its vertical derivative
reads the true frame as the identity. -/
theorem exists_mixedStageCobordismRelativePhaseCoordinates :
    let feature := cobordismFixedBoundaryFeature i u F.matrix
    ∃ (ρ σ : ℝ) (U : Set Features) (Q : Features × W → E),
      0 < ρ ∧ 0 < σ ∧ σ ≤ T.radius ∧ IsOpen U ∧ range feature ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ q : Square, Q (feature q, 0) = 0) ∧
      (∀ (q : Square) (v : E), v ∈ ball 0 σ →
        ‖i (T.tube (q,v)) - i (u q)‖ < ρ / 2 ∧ Q (feature q, i (T.tube (q,v)) - i (u q)) = v) ∧
      ∀ (q : Square) (a : E), fderiv ℝ (fun z : W ↦ Q (feature q,z)) 0 (F.matrix q a) = a := by
  intro feature
  let : CompleteSpace Features := FiniteDimensional.completeSpace ℝ Features
  let K := range feature
  have hK : IsCompact K := isCompact_range feature.continuous
  let O := {z : Features | Injective z.2.2}
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_injectiveOperator.preimage (continuous_snd.comp continuous_snd)
  have hKO : K ⊆ O := by
    rintro _ ⟨q,rfl⟩
    change Injective (F.matrix q)
    intro x y he
    rw [F.matrix_eq, F.matrix_eq] at he
    exact (F.frame q).injective (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ he)
  let L (w : Features) : W →L[ℝ] E := cobordismFixedBoundary_smoothLeftInverse w.2.2
  have hL : ContDiffOn ℝ ∞ L O :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun z hz ↦ show Injective z.2.2 from hz)
  let f := T.smoothReadout
  let f₀ (w : Features) := f (w, 0)
  have hf₀ : ContDiff ℝ ∞ f₀ := T.readout_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hf₀eq (q : Square) : f₀ (feature q) = i (u q) := by
    apply Eq.symm
    exact (congrArg i (T.center_eq q)).symm.trans (T.exact_readout q 0 (mem_ball_self T.radius_pos))
  let G (p : Features × E) : E := L p.1 (f p - f₀ p.1)
  have hπ : MapsTo (Prod.fst : Features × E → Features) (O ×ˢ (univ : Set E)) O :=
    fun _ hp ↦ hp.1
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ (univ : Set E)) :=
    (hL.comp contDiff_fst.contDiffOn hπ).clm_apply
      ((T.readout_smooth.sub (hf₀.comp contDiff_fst)).contDiffOn)
  have hG₀ (w : Features) : G (w,0) = 0 := by simp [G, f₀]
  have hfD (q : Square) : HasFDerivAt (fun v : E ↦ f (feature q,v) - f₀ (feature q)) (F.matrix q) 0 := by
    have h := (hasFDerivAt_fiberDerivative f
      (T.readout_smooth.differentiable (by simp) (feature q,(0 : E)))).sub_const (f₀ (feature q))
    rw [T.center_deriv q] at h
    exact h
  have hDeriv : ∀ w ∈ K, fiberDerivative G (w,0) = 1 := by
    rintro _ ⟨q,rfl⟩
    have h := (L (feature q)).hasFDerivAt.comp (0 : E) (hfD q)
    have hbase : (feature q,(0 : E)) ∈ O ×ˢ (univ : Set E) := ⟨hKO (mem_range_self q), mem_univ _⟩
    have hd := hasFDerivAt_fiberDerivative G
      ((hG.contDiffAt ((hO.prod isOpen_univ).mem_nhds hbase)).differentiableAt (by simp))
    rw [hd.unique h]
    apply ContinuousLinearMap.ext
    intro a
    exact cobordismFixedBoundary_smoothLeftInverse_left (F.matrix q) (hKO (mem_range_self q)) a
  obtain ⟨e,V,κ,hκ,_,hKV,hVT,hKe,_,he,hSmooth⟩ :=
    exists_compact_fibreCoordinateInverse G hK (hO.prod isOpen_univ) hG
      (prod_mono hKO (subset_univ _)) hG₀ hDeriv (half_pos T.radius_pos)
  let R (p : Features × W) : Features × E := (p.1, L p.1 p.2)
  have hπR : MapsTo (Prod.fst : Features × W → Features) (O ×ˢ (univ : Set W)) O :=
    fun _ hp ↦ hp.1
  have hR : ContDiffOn ℝ ∞ R (O ×ˢ (univ : Set W)) :=
    contDiff_fst.contDiffOn.prodMk ((hL.comp contDiff_fst.contDiffOn hπR).clm_apply contDiff_snd.contDiffOn)
  let B := (O ×ˢ (univ : Set W)) ∩ R ⁻¹' e.target
  have hB : IsOpen B := hR.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ) e.open_target
  have hKB : K ×ˢ ({0} : Set W) ⊆ B := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change z = 0 at hz
    subst z
    refine ⟨⟨hKO hw,mem_univ _⟩,?_⟩
    change R (w,0) ∈ e.target
    exact (show R (w,0) = (w,0) from Prod.ext rfl (map_zero _)).symm ▸ hVT ⟨hKV hw,mem_ball_self hκ⟩
  obtain ⟨U,W₀,hU,hW₀,hKU,hW0,hUW⟩ := generalized_tube_lemma hK isCompact_singleton hB hKB
  obtain ⟨ρ,hρ,hρW⟩ := Metric.mem_nhds_iff.mp (hW₀.mem_nhds (hW0 rfl))
  let Q (p : Features × W) : E := (e.symm (R p)).2
  have hUB : U ×ˢ ball (0 : W) ρ ⊆ B := fun _ hz ↦ hUW ⟨hz.1,hρW hz.2⟩
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) :=
    (hSmooth.comp (hR.mono (hUB.trans inter_subset_left)) (fun _ hz ↦ (hUB hz).2)).snd
  have hQ₀ (q : Square) : Q (feature q,0) = 0 := by
    have hKq : feature q ∈ K := mem_range_self q
    have hK0 : (feature q,(0 : E)) ∈ K ×ˢ ({0} : Set E) := ⟨hKq,mem_singleton _⟩
    have hx := e.left_inv (hKe hK0)
    rw [he, hG₀] at hx
    exact congrArg Prod.snd (show e.symm (R (feature q,0)) = (feature q,0) from by simpa [R] using hx)
  let Δ (p : Features × E) := f p - f₀ p.1
  have hΔ : Continuous Δ := (T.readout_smooth.sub (hf₀.comp contDiff_fst)).continuous
  let B' := e.source ∩ Δ ⁻¹' ball (0 : W) (ρ / 2)
  have hB' : IsOpen B' := e.open_source.inter (isOpen_ball.preimage hΔ)
  have hKB' : K ×ˢ ({0} : Set E) ⊆ B' := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change z = 0 at hz
    subst z
    exact ⟨hKe ⟨hw, mem_singleton _⟩, by simpa [Δ,f₀] using (mem_ball_self (x := (0 : W)) (half_pos hρ))⟩
  obtain ⟨U',V',_,hV',hKU',hV0,hUV⟩ := generalized_tube_lemma hK isCompact_singleton hB' hKB'
  obtain ⟨σ',hσ',hσV⟩ := Metric.mem_nhds_iff.mp (hV'.mem_nhds (hV0 rfl))
  let σ := min σ' T.radius
  have hσ : 0 < σ := lt_min hσ' T.radius_pos
  have hσrad : σ ≤ T.radius := min_le_right _ _
  have hRecover (q : Square) (v : E) (hv : v ∈ ball 0 σ) :
      ‖i (T.tube (q,v)) - i (u q)‖ < ρ / 2 ∧ Q (feature q, i (T.tube (q,v)) - i (u q)) = v := by
    have hz : (feature q,v) ∈ B' := hUV ⟨hKU' (mem_range_self q), hσV (ball_subset_ball (min_le_left _ _) hv)⟩
    have hn : ‖Δ (feature q,v)‖ < ρ / 2 := mem_ball_zero_iff.mp hz.2
    have hΔeq : Δ (feature q,v) = i (T.tube (q,v)) - i (u q) := by
      change f (feature q,v) - f₀ (feature q) = _
      have hf : f (feature q,v) = i (T.tube (q,v)) := (T.exact_readout q v (ball_subset_ball hσrad hv)).symm
      rw [hf₀eq,hf]
    refine ⟨hΔeq ▸ hn,?_⟩
    have hq : R (feature q, Δ (feature q,v)) = e (feature q,v) := (he (feature q,v)).symm
    have hleft := e.left_inv hz.1
    rw [← hq, hΔeq] at hleft
    exact congrArg Prod.snd hleft
  refine ⟨ρ,σ,U,Q,hρ,hσ,hσrad,hU,hKU,hQ,hQ₀,hRecover,?_⟩
  intro q a
  have hp : (feature q,(0 : W)) ∈ U ×ˢ ball (0 : W) ρ := ⟨hKU (mem_range_self q),mem_ball_self hρ⟩
  have hQd : DifferentiableAt ℝ (fun z : W ↦ Q (feature q,z)) 0 :=
    (((hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).comp (0 : W)
      (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  have hQd' : HasFDerivAt (fun z : W ↦ Q (feature q,z)) (fderiv ℝ (fun z : W ↦ Q (feature q,z)) 0)
      (f (feature q,0) - f₀ (feature q)) := by
    rw [show f (feature q,0) - f₀ (feature q) = 0 from sub_self _]
    exact hQd.hasFDerivAt
  have hC := hQd'.comp (0 : E) (hfD q)
  have heq : (fun x : E ↦ Q (feature q,f (feature q,x) - f₀ (feature q))) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hσ)] with x hx
    change Q (feature q,f (feature q,x) - f₀ (feature q)) = x
    have hf : f (feature q,x) = i (T.tube (q,x)) := (T.exact_readout q x (ball_subset_ball hσrad hx)).symm
    rw [hf₀eq,hf]
    exact (hRecover q x hx).2
  exact DFunLike.congr_fun (hC.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq heq)) a

end JainFirst.Pairwise
