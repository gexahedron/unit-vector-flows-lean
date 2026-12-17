module

public import JainFirst.Pairwise.CobordismFixedBoundaryLimitResidual
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Quantitative convergence of the actual native linearization slots

The actual coefficient functions converge in operator norm to the
entire true time-dependent constant-chord principal and to zero potential.
All norms use the same physical ambient tube and weighted section.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint fiberDerivative hasFDerivAt_fiberDerivative)
open Analysis (boundedCompositionDomain)
open Native.Slice.Block (uniqueDiffOn_closedStrip)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Op" => (E →L[ℝ] E)

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The true first background jet tends to its original time-dependent
limit at the common actual ambient/frame rate. -/
theorem exists_cobordismFixedBoundary_actualBackground_exp_limit
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    (positive : Bool) {r : ℝ}
    (hRead : CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side positive, mid)) (!positive) r)
    (hFrame : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖C.background (s, t) - cobordismFixedBoundary_limitBackground i u F positive t‖ ≤
        B * Real.exp (-r * |s|) := by
  let f := i ∘ stripMap u
  let m := stripMap F.matrix
  let fa := i (u (side positive, mid))
  let ma := F.matrix (side positive, mid)
  let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
  have hf : ContDiffOn ℝ ∞ f S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hm : ContDiffOn ℝ ∞ m S := F.matrix_smooth
  have hEq : EqOn χ (fun z ↦ (z.2, f z, m z)) S := by
    intro z hz
    change ((chordParameter z.2).val, f z, m z) = (z.2, f z, m z)
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz)) rfl
  have hRead' : ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖f (s, t) - fa‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B, hB, h⟩ := hRead.firstJet i i.contMDiff hu
    refine ⟨B, hB, ?_⟩
    cases positive <;> exact h.mono (fun _ hs t ht ↦ (hs t ht).2)
  obtain ⟨B, hB, hF⟩ := hRead'
  obtain ⟨K, hK, hM⟩ := hFrame.2
  refine ⟨B + K, add_pos hB hK, ?_⟩
  filter_upwards [hF, hM] with s hFs hMs t ht
  let z : Point := (s, t)
  let Df := fderivWithin ℝ f S z
  let Dm := fderivWithin ℝ m S z
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  let ρ := Real.exp (-r * |s|)
  let b := B * ρ
  let k := K * ρ
  have hb : 0 ≤ b := mul_nonneg hB.le (Real.exp_nonneg _)
  have hk : 0 ≤ k := mul_nonneg hK.le (Real.exp_nonneg _)
  have hDf : ‖Df‖ ≤ b := (le_add_of_nonneg_left (norm_nonneg _)).trans (hFs t ht)
  have hDm : ‖Dm‖ ≤ k := (le_add_of_nonneg_left (norm_nonneg _)).trans (hMs t ht)
  have hVf : ‖f z - fa‖ ≤ b := (le_add_of_nonneg_right (norm_nonneg _)).trans (hFs t ht)
  have hVm : ‖m z - ma‖ ≤ k := (le_add_of_nonneg_right (norm_nonneg _)).trans (hMs t ht)
  have hD : fderivWithin ℝ χ S z = L.prod (Df.prod Dm) := by
    rw [fderivWithin_congr' hEq ht]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hf.differentiableOn (by simp)) z ht).hasFDerivWithinAt.prodMk
        ((hm.differentiableOn (by simp)) z ht).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z ht)
  have hSub : L.prod (Df.prod Dm) - L.prod 0 = (0 : Point →L[ℝ] ℝ).prod (Df.prod Dm) := by
    apply ContinuousLinearMap.ext
    intro w
    change (L w, Df w, Dm w) - (L w, 0, 0) = (0, Df w, Dm w)
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  have hSum : (B + K) * Real.exp (-r * |s|) = b + k := add_mul _ _ _
  rw [C.background_exact _ ht]
  change ‖(χ z, fderivWithin ℝ χ S z) - ((t, fa, ma), L.prod 0)‖ ≤ _
  rw [hD, hEq ht]
  change ‖((t, f z, m z), L.prod (Df.prod Dm)) - ((t, fa, ma), L.prod 0)‖ ≤ _
  rw [Prod.mk_sub_mk, hSub, hSum]
  simp only [ContinuousLinearMap.opNorm_prod, Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero, max_le_iff]
  exact ⟨⟨add_nonneg hb hk, hVf.trans (le_add_of_nonneg_right hk), hVm.trans (le_add_of_nonneg_left hb)⟩,
    add_nonneg hb hk, hDf.trans (le_add_of_nonneg_right hk), hDm.trans (le_add_of_nonneg_left hb)⟩

private theorem fixedBoundary_fibreDiffOn
    {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Z × V → V} {O : Set (Z × V)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun p ↦ fiberDerivative f p) O := by
  exact (hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const

private theorem fixedBoundary_lipschitz_of_compact
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y}
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) :
    ∃ L ≥ (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hL : LocallyLipschitzOn K g := by
    intro x hx
    obtain ⟨L, T', hT', hL⟩ := (hg.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨L, T', mem_nhdsWithin_of_mem_nhds hT', hL⟩
  obtain ⟨L, hL⟩ := hL.exists_lipschitzOnWith_of_compact hK
  exact ⟨L, L.property, fun x hx y hy ↦ by
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy⟩

/-- Both genuine linearized coefficients are smooth functions of the
actual background. This concerns the zeroth order slot of the exact
derivative, not the nonlinear residual's value. -/
theorem contDiffOn_cobordismFixedBoundary_linearCoefficients
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    ContDiffOn ℝ ∞ (fun b : Jets ↦ (C.principal (b, (0 : E)),
        fderiv ℝ (fun x : E ↦ C.zerothResidual (b, x)) 0)) C.U := by
  let O := C.U ×ˢ ball (0 : E) C.S.radius
  let g (b : Jets) := (b, (0 : E))
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk contDiff_const
  have hO : IsOpen O := C.U_open.prod isOpen_ball
  have hTo : MapsTo g C.U O := fun b hb ↦ ⟨hb, mem_ball_self C.S.radius_pos⟩
  have hD' : ContDiffOn ℝ ∞ (fun b : Jets ↦ fiberDerivative C.zerothResidual (g b)) C.U :=
    (fixedBoundary_fibreDiffOn hO C.zerothResidual_smooth).comp hg.contDiffOn hTo
  apply (C.principal_smooth.comp hg.contDiffOn hTo).prodMk (hD'.congr ?_)
  intro b hb
  exact (hasFDerivAt_fiberDerivative C.zerothResidual (p := g b)
    ((C.zerothResidual_smooth.contDiffAt (hO.mem_nhds (hTo hb))).differentiableAt (by simp))).fderiv

/-- The exact native linearization slots converge exponentially to the
full time-dependent end principal and zero potential. The proof uses
the closure of the genuine background, not a respecified open domain. -/
theorem exists_cobordismFixedBoundary_actualCoefficients_exp_limit
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    (positive : Bool) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hRead : CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side positive, mid)) (!positive) r)
    (hFrame : CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|))) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖C.principal (C.background (s, t), 0) -
          C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0)‖ +
      ‖fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background (s, t), x)) 0‖ ≤
        B * Real.exp (-r * |s|) := by
  let b := C.background
  let limBg := cobordismFixedBoundary_limitBackground i u F positive
  let G (q : Jets) : Op × Op :=
    (C.principal (q, 0), fderiv ℝ (fun x : E ↦ C.zerothResidual (q, x)) 0)
  have hrho := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨B, hB, hJ⟩ := exists_cobordismFixedBoundary_actualBackground_exp_limit C hu positive hRead hFrame
  have hBT := hrho.const_mul B
  rw [mul_zero] at hBT
  have hRange (t : ℝ) (ht : t ∈ Width) : limBg t ∈ closure (range b) := by
    have H := hJ.mono (fun s hs ↦ hs t ht)
    have hlim : Tendsto (fun s : ℝ ↦ ‖b (s, t) - limBg t‖) (tail positive) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun s : ℝ ↦ norm_nonneg (b (s, t) - limBg t))) H hBT
    have hlim' : Tendsto (fun s : ℝ ↦ b (s, t)) (tail positive) (𝓝 (limBg t)) :=
      (tendsto_iff_norm_sub_tendsto_zero (f := fun s : ℝ ↦ b (s, t))
        (a := tail positive) (b := limBg t)).2 hlim
    have hNe : (tail positive).NeBot := by
      cases positive
      · exact atBot_neBot
      · exact atTop_neBot
    exact mem_closure_of_tendsto hlim' (Eventually.of_forall (fun s ↦ mem_range_self (s, t)))
  let K := closure (range b)
  have hK : IsCompact K := b.isBounded_range.isCompact_closure
  have hKU : K ⊆ C.U := C.background_mem
  have hG : ContDiffOn ℝ 1 G C.U := (contDiffOn_cobordismFixedBoundary_linearCoefficients C).of_le (by simp)
  obtain ⟨L, hL₀, hL⟩ := fixedBoundary_lipschitz_of_compact hK C.U_open hKU hG
  refine ⟨2 * (L + 1) * B, by positivity, ?_⟩
  filter_upwards [hJ] with s hs t ht
  let ρ := Real.exp (-r * |s|)
  have ht' : t ∈ Width := Ioo_subset_Icc_self ht
  have he := hL (b (s, t)) (subset_closure (mem_range_self (s, t))) (limBg t) (hRange t ht')
  have hZ : (G (limBg t)).2 = 0 := cobordismFixedBoundary_limitZerothResidual_fderiv_zero C positive t ht hFace hFrame.1
  have hBound : ‖G (b (s, t)) - G (limBg t)‖ ≤ (L + 1) * B * ρ := by
    exact he.trans ((mul_le_mul_of_nonneg_left (hs t ht') hL₀).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hB.le (Real.exp_nonneg _))))
  have hE := (norm_prod_le_iff.1 hBound)
  rw [Prod.fst_sub, Prod.snd_sub, hZ, sub_zero] at hE
  change ‖(G (b (s, t))).1 - (G (limBg t)).1‖ + ‖(G (b (s, t))).2‖ ≤ _
  calc
    _ ≤ (L + 1) * B * ρ + (L + 1) * B * ρ := add_le_add hE.1 hE.2
    _ = _ := by ring

end JainFirst.Pairwise
