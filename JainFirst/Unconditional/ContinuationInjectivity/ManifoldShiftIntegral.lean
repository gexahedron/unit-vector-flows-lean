module

public import JainFirst.Analysis.StripShiftIntegral
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Scalar observations of physical shifts on a manifold

Only the strip variable is translated. Moving the translation into a fixed
smooth scalar kernel makes its derivative continuous for the compact-open
topology on physical maps, without differentiating those maps. The target
may be the compact or moving target of an original continuation problem.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Analysis

set_option autoImplicit false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace Y]

/-- The derivative in the Euclidean strip variable is jointly continuous.
No choice of tangent coordinates on the physical target is used. -/
theorem continuous_partial_strip_derivative
    (K : Point × M → ℝ) (hK : ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) 1 K) (e : Point) :
    Continuous (fun p : Point × M ↦ fderiv ℝ (fun z ↦ K (z, p.2)) p.1 e) := by
  have hSwap : ContMDiff (ModelWithCorners.prod I IP) 𝓘(ℝ) (0 + 1)
      (uncurry fun (x : M) (z : Point) ↦ K (z, x)) :=
    hK.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hd : ContMDiff (ModelWithCorners.prod I IP) 𝓘(ℝ, Point →L[ℝ] ℝ) 0
      (fun p : M × Point ↦ fderiv ℝ (fun z ↦ K (z, p.1)) p.2) :=
    fun _ ↦ hSwap.contMDiffAt.fderiv_right le_rfl
  exact ((hd.comp (contMDiff_snd.prodMk contMDiff_fst)).clm_apply
    (contMDiff_const (c := e))).continuous

/-- A compactly supported scalar observation has a continuous shift
derivative for arbitrary continuously varying physical maps into the same
manifold. The derivative acts on the fixed kernel, never on a map parameter. -/
theorem manifoldShiftIntegral_hasDerivAt_continuous
    (K : Point × M → ℝ) (hK : ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) 1 K)
    {C : Set Point} (hC : IsCompact C)
    (hKs : ∀ z m, z ∉ C → K (z, m) = 0) (e : Point)
    (v : Y → Point → M) (hv : Continuous (uncurry v)) :
    Continuous (fun p : ℝ × Y ↦ stripShiftIntegral K e (v p.2) p.1) ∧
    Continuous (fun p : ℝ × Y ↦
      ∫ z, fderiv ℝ (fun w ↦ K (w, v p.2 z)) (z - p.1 • e) (-e)) ∧
    ∀ r y, HasDerivAt (stripShiftIntegral K e (v y))
      (∫ z, fderiv ℝ (fun w ↦ K (w, v y z)) (z - r • e) (-e)) r := by
  let D (p : ℝ × Y) (z : Point) := K (z - p.1 • e, v p.2 z)
  let D₁ (p : ℝ × Y) (z : Point) :=
    fderiv ℝ (fun w ↦ K (w, v p.2 z)) (z - p.1 • e) (-e)
  have heval : Continuous (fun p : (ℝ × Y) × Point ↦
      (p.2 - p.1.1 • e, v p.1.2 p.2)) :=
    (continuous_snd.sub (continuous_fst.fst.smul continuous_const)).prodMk
      (hv.comp (continuous_fst.snd.prodMk continuous_snd))
  have hD : Continuous (uncurry D) := hK.continuous.comp heval
  have hD₁ : Continuous (uncurry D₁) :=
    (continuous_partial_strip_derivative K hK (-e)).comp heval
  have hSlice (m : M) : ContDiff ℝ 1 (fun z ↦ K (z, m)) :=
    (hK.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have htsupp (m : M) : tsupport (fun z ↦ K (z, m)) ⊆ C :=
    hC.isClosed.closure_subset_iff.2
      (support_subset_iff'.2 fun z hz ↦ hKs z m hz)
  have hD₁z (p : ℝ × Y) (z : Point) (hz : z - p.1 • e ∉ C) : D₁ p z = 0 := by
    dsimp only [D₁]
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (htsupp _ h)), zero_apply]
  have hShift (r₀ : ℝ) : ∃ C' : Set Point, IsCompact C' ∧
      ∀ r ∈ ball r₀ 1, ∀ z ∉ C', z - r • e ∉ C := by
    let addShift : Point × ℝ → Point := fun p ↦ p.1 + p.2 • e
    let C' := addShift '' (C ×ˢ closedBall r₀ 1)
    refine ⟨C', (hC.prod (isCompact_closedBall r₀ 1)).image
      (continuous_fst.add (continuous_snd.smul continuous_const)),
      fun r hr z hz hc ↦ hz ?_⟩
    exact ⟨(z - r • e, r), ⟨hc, ball_subset_closedBall hr⟩, sub_add_cancel _ _⟩
  have hIntegral (L : (ℝ × Y) → Point → ℝ) (hL : Continuous (uncurry L))
      (hLz : ∀ p z, z - p.1 • e ∉ C → L p z = 0) :
      Continuous (fun p ↦ ∫ z, L p z) := by
    apply continuous_iff_continuousAt.2
    intro p
    obtain ⟨C', hc', hC'⟩ := hShift p.1
    let U := ball p.1 1 ×ˢ (univ : Set Y)
    have ho : IsOpen U := isOpen_ball.prod isOpen_univ
    have hp : p ∈ U := ⟨mem_ball_self one_pos, mem_univ _⟩
    exact (continuousOn_integral_of_compact_support (μ := volume) (s := U) hc'
      hL.continuousOn (fun q z hq hz ↦ hLz q z (hC' q.1 hq.1 z hz))).continuousAt
        (ho.mem_nhds hp)
  have hp (r : ℝ) (y : Y) (z : Point) :
      HasDerivAt (fun a ↦ D (a, y) z) (D₁ (r, y) z) r := by
    let L := (1 : ℝ →L[ℝ] ℝ).smulRight (-e)
    have he (a : ℝ) : z + L a = z - a • e := by simp [L, sub_eq_add_neg]
    have hl : HasFDerivAt (fun a ↦ z - a • e) L r :=
      (L.hasFDerivAt.const_add z).congr_of_eventuallyEq
        (Eventually.of_forall fun a ↦ (he a).symm)
    simpa [D, D₁, L, comp_def] using
      (((hSlice (v y z)).differentiable (by simp) _).hasFDerivAt.comp r hl).hasDerivAt
  refine ⟨?_, hIntegral D₁ hD₁ hD₁z, fun r y ↦ ?_⟩
  · simpa only [stripShiftIntegral_eq] using
      hIntegral D hD (fun p z hz ↦ hKs _ _ hz)
  · obtain ⟨C', hc', hC'⟩ := hShift r
    have hLift : Continuous (fun p : ℝ × Point ↦ ((p.1, y), p.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have hD' : ∀ a ∈ ball r 1, Continuous (fun z ↦ D (a, y) z) :=
      fun a _ ↦ hD.comp (continuous_const.prodMk continuous_id)
    have hm : ContinuousOn (uncurry (fun a z ↦ D₁ (a, y) z)) (ball r 1 ×ˢ univ) :=
      (hD₁.comp hLift).continuousOn
    have hresult := hasDerivAt_integral_of_compact_support (μ := volume)
      (Metric.ball_mem_nhds r one_pos) hc' hD' hm (fun a _ z ↦ hp a y z)
      (fun a ha z hz ↦ hKs _ _ (hC' a ha z hz))
    have heq : stripShiftIntegral K e (v y) = fun a ↦ ∫ z, D (a, y) z :=
      funext fun a ↦ stripShiftIntegral_eq K e (v y) a
    rw [heq]
    exact hresult

end JainFirst.Unconditional.ContinuationInjectivity
