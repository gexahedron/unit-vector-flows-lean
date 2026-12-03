module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates
public import JainFirst.Pairwise.CobordismFixedBoundaryRetraction
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Small embedded-target injectivity of the actual phase coordinates

The smooth readback is already a left inverse on small actual tube
values. Here its projection is injective on the adjacent genuine target,
not on arbitrary normal displacements. The true ambient retraction
makes the derivative of the omitted normal term zero at the centre.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 190000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "feature" => (cobordismFixedBoundaryFeature i u F.matrix)
local notation "centre" => (fun q : Square ↦ i (u q))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The derivative of the ambient readout of the actual retraction
takes values in the literal image of the original physical frame. -/
private theorem mixedStageCobordismRelative_retractionDerivative_range
    {V : Set W} (hV : IsOpen V) (hVc : ∀ q : Square, centre q ∈ V)
    {r : W → M} (hr : ContMDiffOn 𝓘(ℝ, W) I ∞ r V) (hid : ∀ x, r (i x) = x)
    {R : W → W} (heR : EqOn R (i ∘ r) V) (q : Square) (v : W) :
    ∃ a : E, fderiv ℝ R (centre q) v = F.matrix q a := by
  have hn := hV.mem_nhds (hVc q)
  have he : R =ᶠ[𝓝 (centre q)] i ∘ r := by
    filter_upwards [hn] with x hx
    exact heR hx
  have hC := mfderiv_comp_apply (centre q)
    (i.contMDiff.mdifferentiableAt (by simp) (x := r (centre q)))
    ((hr.contMDiffAt hn).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, ← he.fderiv_eq] at hC
  have hbase : r (centre q) = u q := hid (u q)
  let a : E := mfderiv 𝓘(ℝ, W) I r (centre q) v
  have hc : fderiv ℝ R (centre q) v = mfderiv I 𝓘(ℝ, W) i (u q) a := by
    change fderiv ℝ R (centre q) v = mfderiv I 𝓘(ℝ, W) i (r (centre q)) a at hC
    rwa [hbase] at hC
  refine ⟨(F.frame q).symm a,?_⟩
  rw [F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
  exact hc

/-- On one uniform ambient ball, the already selected actual readback
is injective on true embedded target values, even away from known tube
images. No coverage of weighted Sobolev states is used. -/
theorem exists_mixedStageCobordismRelativePhaseCoordinates_injOnTarget
    {U : Set Features} (hU : IsOpen U) (hFeat : range feature ⊆ U)
    {ρ : ℝ} (hρ : 0 < ρ) (Q : Features × W → E)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ))
    (hQd : ∀ (q : Square) (a : E),
      fderiv ℝ (fun z : W ↦ Q (feature q,z)) 0 (F.matrix q a) = a) :
    ∃ r > (0 : ℝ), ∀ q : Square,
      InjOn (fun y : M ↦ Q (feature q,i y - centre q)) {y | ‖i y - centre q‖ < r} := by
  let : Nonempty M := ⟨u (chordStart,chordStart)⟩
  have hKc : IsCompact (range centre) := isCompact_range (i.contMDiff.continuous.comp u.continuous)
  obtain ⟨V,r,R,hV,hKcV,hr,hid,hR,hRet⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout i hKc
      (fun _ hx ↦ match hx with | ⟨q,hq⟩ => ⟨u q,hq⟩)
  have hVc (q : Square) : centre q ∈ V := hKcV (mem_range_self q)
  have hFix (y : M) (hy : i y ∈ V) : R (i y) = i y := by
    rw [hRet hy, Function.comp_apply, hid]
  let unpack (p : Features × W) : W := p.1.2.1 + p.2
  let projected (p : Features × W) : Features × W := (p.1, R (unpack p) - p.1.2.1)
  let Φ (p : Features × W) : W := R (unpack p) - p.1.2.2 (Q (projected p))
  let O := projected ⁻¹' (U ×ˢ ball (0 : W) ρ)
  have hUnpack : ContDiff ℝ ∞ unpack := contDiff_fst.snd.fst.add contDiff_snd
  have hProjected : ContDiff ℝ ∞ projected :=
    contDiff_fst.prodMk ((hR.comp hUnpack).sub contDiff_fst.snd.fst)
  have hO : IsOpen O := (hU.prod isOpen_ball).preimage hProjected.continuous
  have hΦ : ContDiffOn ℝ ∞ Φ O := (hR.comp hUnpack).contDiffOn.sub
    (contDiff_fst.snd.snd.contDiffOn.clm_apply (hQ.comp hProjected.contDiffOn fun _ hp ↦ hp))
  have hUnpack0 (q : Square) : unpack (feature q,0) = centre q := by
    change centre q + (0 : W) = centre q
    exact add_zero _
  have hProjected0 (q : Square) : projected (feature q,0) = (feature q,0) := by
    change (feature q,R (unpack (feature q,0)) - centre q) = (feature q,0)
    rw [hUnpack0,hFix (u q) (hVc q),sub_self]
  have hO0 (q : Square) : (feature q,(0 : W)) ∈ O := by
    change projected (feature q,0) ∈ U ×ˢ ball 0 ρ
    rw [hProjected0]
    exact ⟨hFeat (mem_range_self q),mem_ball_self hρ⟩
  have hZero (q : Square) : fiberDerivative Φ (feature q,0) = 0 := by
    let L := fderiv ℝ (fun v : W ↦ Q (feature q,v)) 0
    let K := fderiv ℝ R (centre q)
    have hRvert : HasFDerivAt (fun v : W ↦ R (unpack (feature q,v))) K 0 := by
      have hRAt : HasFDerivAt R K (centre q + (0 : W)) := by
        rw [add_zero]
        exact (hR.differentiable (by simp) (centre q)).hasFDerivAt
      have hh := hRAt.comp (0 : W) ((hasFDerivAt_id (0 : W)).const_add (centre q))
      change HasFDerivAt (fun v : W ↦ R (centre q + v)) K 0
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using hh
    have hQvert₀ : HasFDerivAt (fun v : W ↦ Q (feature q,v)) L 0 := by
      have hbase : (feature q,(0 : W)) ∈ U ×ˢ ball (0 : W) ρ :=
        ⟨hFeat (mem_range_self q),mem_ball_self hρ⟩
      exact (((hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hbase)).comp (0 : W)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hQvert : HasFDerivAt (fun v : W ↦ Q (feature q,v)) L (R (unpack (feature q,0)) - centre q) := by
      rw [hUnpack0,hFix (u q) (hVc q),sub_self]
      exact hQvert₀
    have hChain := hQvert.comp (0 : W) (hRvert.sub_const (centre q))
    have hΦd : HasFDerivAt (fun v : W ↦ Φ (feature q,v))
        (K - (F.matrix q).comp (L.comp K)) 0 := hRvert.sub ((F.matrix q).hasFDerivAt.comp 0 hChain)
    have hZeroOp : K - (F.matrix q).comp (L.comp K) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨a,ha⟩ := mixedStageCobordismRelative_retractionDerivative_range F hV hVc hr hid hRet q v
      change K v = F.matrix q a at ha
      change K v - F.matrix q (L (K v)) = 0
      have hL : L (F.matrix q a) = a := hQd q a
      rw [ha,hL,sub_self]
    rw [hZeroOp] at hΦd
    exact (hasFDerivAt_fiberDerivative Φ
      ((hΦ.contDiffAt (hO.mem_nhds (hO0 q))).differentiableAt (by simp))).unique hΦd
  let KD := range feature ×ˢ ({0} : Set W)
  have hKD : IsCompact KD := (isCompact_range (cobordismFixedBoundaryFeature i u F.matrix).continuous).prod isCompact_singleton
  let U₁ := (O ∩ (fiberDerivative Φ) ⁻¹' ball (0 : W →L[ℝ] W) ((1 : ℝ) / 2)) ∩ unpack ⁻¹' V
  have hD : ContinuousOn (fiberDerivative Φ) O := by
    change ContinuousOn (fun p ↦ (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ Features W)) O
    exact ((hΦ.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn).clm_comp continuousOn_const
  have hU₁ : IsOpen U₁ := (hD.isOpen_inter_preimage hO isOpen_ball).inter
    (hV.preimage hUnpack.continuous)
  have hKDU : KD ⊆ U₁ := by
    rintro ⟨b,v⟩ ⟨⟨q,rfl⟩,hv⟩
    change v = (0 : W) at hv
    subst v
    refine ⟨⟨hO0 q,?_⟩,?_⟩
    · change fiberDerivative Φ (feature q,0) ∈ ball _ _
      rw [hZero q]
      exact mem_ball_self (by norm_num)
    · change unpack (feature q,0) ∈ V
      rw [hUnpack0]
      exact hVc q
  obtain ⟨ε,hε,hεU⟩ := hKD.exists_thickening_subset_open hU₁ hKDU
  have hInto (q : Square) (v : W) (hv : v ∈ ball 0 ε) : (feature q,v) ∈ U₁ := by
    apply hεU
    refine mem_thickening_iff.mpr ⟨(feature q,0),⟨mem_range_self q,mem_singleton _⟩,?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mem_ball.mp hv
  refine ⟨ε,hε,?_⟩
  intro q y hy z hz hQeq
  let v : W := i y - centre q
  let w : W := i z - centre q
  have hv : v ∈ ball 0 ε := mem_ball_zero_iff.mpr hy
  have hw : w ∈ ball 0 ε := mem_ball_zero_iff.mpr hz
  have hdiff (a : W) (ha : a ∈ ball (0 : W) ε) :
      HasFDerivAt (fun b : W ↦ Φ (feature q,b)) (fiberDerivative Φ (feature q,a)) a :=
    hasFDerivAt_fiberDerivative Φ ((hΦ.contDiffAt (hO.mem_nhds (hInto q a ha).1.1)).differentiableAt (by simp))
  have hsmall := (convex_ball (0 : W) ε).norm_image_sub_le_of_norm_fderiv_le
    (fun a ha ↦ (hdiff a ha).differentiableAt)
    (fun a ha ↦ by
      rw [(hdiff a ha).fderiv]
      exact (mem_ball_zero_iff.mp (hInto q a ha).1.2).le) hv hw
  change ‖Φ (feature q,w) - Φ (feature q,v)‖ ≤ (1 / 2 : ℝ) * ‖w-v‖ at hsmall
  have hEval (x : M) (hx : i x - centre q ∈ ball (0 : W) ε) :
      Φ (feature q,i x - centre q) = i x - F.matrix q (Q (feature q,i x - centre q)) := by
    have he : unpack (feature q,i x - centre q) = i x := by
      change centre q + (i x - centre q) = _
      abel
    have hVx := (hInto q (i x - centre q) hx).2
    change unpack (feature q,i x - centre q) ∈ V at hVx
    rw [he] at hVx
    unfold Φ projected
    rw [he,hFix x hVx]
    rfl
  change Q (feature q,v) = Q (feature q,w) at hQeq
  rw [hEval z hw,hEval y hv] at hsmall
  change ‖(i z - F.matrix q (Q (feature q,w))) -
    (i y - F.matrix q (Q (feature q,v)))‖ ≤ _ at hsmall
  rw [hQeq] at hsmall
  have hdiff' : (i z - F.matrix q (Q (feature q,w))) -
      (i y - F.matrix q (Q (feature q,w))) = w - v := by
    dsimp only [v,w]
    abel
  rw [hdiff'] at hsmall
  have hzero : ‖w - v‖ = 0 := by linarith [norm_nonneg (w - v)]
  apply i.isSmoothEmbedding.isEmbedding.injective
  have he := congrArg (fun x : W ↦ x + centre q) (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  simpa only [v,w,sub_add_cancel] using he

end JainFirst.Pairwise
