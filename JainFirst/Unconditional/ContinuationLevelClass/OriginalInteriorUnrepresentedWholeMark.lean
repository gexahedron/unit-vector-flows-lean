module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass
import all JainFirst.StripBubble2Separation
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Order.Interval.Set.Infinite

/-! Whole original neighborhoods at unrepresented interior attachment points.
Both plane charts and strictly interior points of signed half-plane charts
use their actual physical source geometry. The maps, scales and clock are
the original maximal packing's, before any surgery. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)
local notation "SO" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

private theorem signed_affine_dist (c : ℂ) (d : ℝ) (x y : ℂ) :
    dist (planeRescale c d x) (planeRescale c d y) = |d| * dist x y := by
  simp only [planeRescale,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs]

private theorem signed_affine_closed_ball (c : ℂ) {d : ℝ} (hd : d ≠ 0) (q : ℂ) (r : ℝ) :
    planeRescale c d '' closedBall q r = closedBall (planeRescale c d q) (|d| *r) := by
  have hD : 0 < |d| := abs_pos.2 hd
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_closedBall,signed_affine_dist]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) hD.le
  · intro hz
    let y := d⁻¹ • (z-c)
    have hRead : planeRescale c d y = z := by
      dsimp only [planeRescale,y]
      rw [smul_smul,mul_inv_cancel₀ hd,one_smul]
      abel
    refine ⟨y,?_,hRead⟩
    have h := mem_closedBall.1 hz
    rw [← hRead,signed_affine_dist] at h
    exact mem_closedBall.2 ((mul_le_mul_iff_right₀ hD).1 h)

private theorem native_shape_interior_ball_source
    {c : ℕ → ℂ} {d : ℕ → ℝ} {S : Set ℂ}
    (hShape : NativePhysicalChartShape c d S) (shift : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, d n ≠ 0) (hd₀ : Tendsto d atTop (𝓝 0))
    {q : ℂ} {r : ℝ} (_hr : 0 < r) (hBall : closedBall q r ⊆ interior S) :
    ∀ᶠ n in atTop, MapsTo (planeRescale (c n-(shift n:ℂ)) (d n)) (closedBall q r) SO := by
  let B := ‖q‖+r+1
  have hBound (z : ℂ) (hz : z ∈ closedBall q r) : |z.im| < B := by
    have hn : ‖z‖ ≤ ‖z-q‖+‖q‖ := by
      calc
        ‖z‖ = ‖(z-q)+q‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hz' : ‖z-q‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.1 hz
    exact (Complex.abs_im_le_norm z).trans_lt (by dsimp [B]; linarith)
  have hIm (n : ℕ) (z : ℂ) :
      (planeRescale (c n-(shift n:ℂ)) (d n) z).im = (c n).im+d n*z.im := by
    simp only [planeRescale,Complex.add_im,Complex.sub_im,Complex.ofReal_im,
      Complex.real_smul,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero]
  cases hE : hShape.edge with
  | none =>
    have hClear := hShape.planeClearance hE
    filter_upwards [hd,hClear.1.eventually_ge_atTop B,hClear.2.eventually_ge_atTop B] with n hn hLo hHi z hz
    have hD : 0 < |d n| := abs_pos.2 hn
    have hLo' := (le_div_iff₀ hD).1 hLo
    have hHi' := (le_div_iff₀ hD).1 hHi
    have hZI : |d n*z.im| < |d n| *B := by
      rw [abs_mul]
      exact mul_lt_mul_of_pos_left (hBound z hz) hD
    obtain ⟨hZL,hZU⟩ := abs_lt.1 hZI
    change (planeRescale (c n-(shift n:ℂ)) (d n) z).im ∈ Ioo (0:ℝ) 1
    rw [hIm]
    exact ⟨by nlinarith only [hLo',hZL],by nlinarith only [hHi',hZU]⟩
  | some top =>
    have hDom : S = boundaryHalfPlane := by
      simpa only [hE,compactRootDomain] using hShape.domain_eq
    have hPos (z : ℂ) (hz : z ∈ closedBall q r) : 0 < z.im := by
      have h := hBall hz
      rw [hDom,show boundaryHalfPlane = {z : ℂ | 0 ≤ z.im} from rfl,
        Complex.interior_setOfPred_le_im] at h
      exact h
    have hSmall : Tendsto (fun n ↦ |d n| *B) atTop (𝓝 0) := by
      simpa only [abs_zero,zero_mul] using hd₀.abs.mul_const B
    filter_upwards [hShape.literalEdge top hE,hShape.signedEdge top hE,
      hSmall.eventually (Iio_mem_nhds zero_lt_one)] with n hEdge hSign hSmallN z hz
    have hZI : |d n*z.im| < 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hBound z hz).le (abs_nonneg _)).trans_lt hSmallN
    change (planeRescale (c n-(shift n:ℂ)) (d n) z).im ∈ Ioo (0:ℝ) 1
    rw [hIm,hEdge]
    cases top
    · simp only [Bool.false_eq_true,ite_false] at hSign ⊢
      exact ⟨by linarith [mul_pos hSign (hPos z hz)],by linarith [(abs_lt.1 hZI).2]⟩
    · simp only [ite_true] at hSign ⊢
      exact ⟨by linarith [(abs_lt.1 hZI).1],by linarith [mul_neg_of_neg_of_pos hSign (hPos z hz)]⟩

private theorem finite_free_point_in_ball (Z : Finset ℂ) (q : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball q r, y ∉ Z := by
  have hFin : {t : ℝ | q+(t:ℂ) ∈ Z}.Finite :=
    Set.Finite.preimage (fun x _ y _ h ↦ Complex.ofReal_injective (add_left_cancel h))
      Z.finite_toSet
  have hExists : ∃ t ∈ Ioo (0:ℝ) r, q+(t:ℂ) ∉ Z := by
    by_contra! h
    exact (Set.Ioo_infinite hr) (hFin.subset (fun t ht ↦ h t ht))
  obtain ⟨t,ht,hz⟩ := hExists
  refine ⟨q+(t:ℂ),?_,hz⟩
  simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht.1] using ht.2

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "IG" => ModelWithCorners.prod IR I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Every unrepresented interior attachment has a whole original
neighborhood entering its own filled value. The mass estimate is
derived from actual maximality, and the same original clock is retained.
For a half-plane parent this theorem applies to positive imaginary part;
the real boundary is handled by the signed half-disc theorem. -/
theorem frozen_actual_interior_whole_mark_of_no_old_descendant
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N) {site : ℂ} (hSite : site ∈ P.attachment parent)
    (hInterior : site ∈ interior (P.domain parent))
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hNoDescendant : ¬ ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)) :
    ∀ Vmark ∈ 𝓝 (P.map parent site), ∃ r > 0, ball site r ⊆ P.domain parent ∧
      ∀ᶠ n in atTop, MapsTo
        (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent) n)
        (ball site r) Vmark := by
  classical
  let shift := a (level (Q.root parent)) ∘ R.select
  let c (n : ℕ) := P.center parent n-(shift n:ℂ)
  let d := P.scale parent
  let w := selectedBubbleWindowMap u P.subsequence shift
  let A := closedBall (p (Q.root parent)) 1
  let Vsrc := openStrip ∩ ball (p (Q.root parent)) 1
  let dens (n : ℕ) := affineDensityPullback (P.center parent n) (d n)
    (continuationBubbleComplexDensity (u (P.subsequence n)))
  have hAnchor : NativeAffineRootAnchor shift (P.center parent) d (p (Q.root parent)) :=
    hActual.shapes.anchors.anchor parent
  have hd : ∀ᶠ n in atTop, d n ≠ 0 := P.scale_nonzero parent
  have hDens (n : ℕ) : Integrable (dens n) ∧ ∀ z, 0 ≤ dens n z :=
    original_signed_parent_density_control (u (P.subsequence n)) (P.center parent n) (d n)
  have hMass := frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant
    hf gap Q R hMax hActual parent hSite G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
    hNoDescendant (univ : Set ℂ)
  have hMass' : ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ z in closedBall site r, dens n z) < θ := by
    simpa only [univ_inter,dens,d] using hMass
  have hCont : ContinuousOn (P.map parent) (P.domain parent) :=
    (Q.terminal parent).continuousOn_affine
  have hSiteS : site ∈ P.domain parent := interior_subset hInterior
  have hpK : P.map parent site ∈ K' (Q.root parent) :=
    (Q.terminal parent).original_root_ray_confined.1 hSiteS
  have hVsrc : IsOpen Vsrc := (isOpen_Ioo.preimage continuous_snd).inter isOpen_ball
  have hVA : Vsrc ⊆ A := fun _ hz ↦ ball_subset_closedBall hz.2
  have hVS : Vsrc ⊆ closedStrip := fun _ hz ↦ ⟨hz.1.1.le,hz.1.2.le⟩
  have hReadMap (n : ℕ) (z : ℂ) :
      w n (L (planeRescale (c n) (d n) z)) =
        nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) d n z := by
    rw [show w n = selectedBubbleWindowMap u P.subsequence shift n from rfl,
      selectedBubbleWindowMap_eq]
    change stripMap (u (P.subsequence n)).map
      (L (planeRescale (c n) (d n) z)+(shift n,0)) =
      stripMap (u (P.subsequence n)).map (L (planeRescale (P.center parent n) (d n) z))
    congr 1
    rw [← show L (shift n : ℂ) = (shift n,0) from by
      simp [Complex.equivRealProdCLM_apply], ← map_add]
    congr 1
    dsimp only [c,planeRescale]
    abel
  intro Vmark hMark
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.1 hMark
  obtain ⟨θ,hθ,hOsc⟩ := ContinuationLevelClass.exists_original_native_interior_disc_oscillation
    hf (D' (Q.root parent)) he he'.contMDiff (isCompact_closedBall _ _) hK
    (mem_closedBall_self zero_le_one) hpK (show 0 < ε/3 by positivity)
  have hSN : P.domain parent ∈ 𝓝 site :=
    mem_of_superset (isOpen_interior.mem_nhds hInterior) interior_subset
  have hAt : ContinuousAt (P.map parent) site := (hCont site hSiteS).continuousAt hSN
  obtain ⟨r₀,hr₀,hRadius⟩ := Metric.mem_nhds_iff.1
    (inter_mem (isOpen_interior.mem_nhds hInterior)
      (hAt.preimage_mem_nhds (ball_mem_nhds _ (show 0 < ε/3 by positivity))))
  obtain ⟨r₁,hr₁,hSmallMass⟩ := hMass' (θ/2) (half_pos hθ)
  let r := min r₁ (r₀/2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₀)
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrr₀ : r < r₀ := (min_le_right _ _).trans_lt (by linarith)
  let T := closedBall site r
  let Tn (n : ℕ) := planeRescale (c n) (d n) '' T
  have hTc : IsCompact T := isCompact_closedBall _ _
  have hTnc (n : ℕ) : IsCompact (Tn n) := isCompact_affineFootprint hTc (c n) (d n)
  have hTRadius : T ⊆ ball site r₀ := closedBall_subset_ball hrr₀
  have hTInterior : T ⊆ interior (P.domain parent) := fun _ hz ↦ (hRadius (hTRadius hz)).1
  have hMassT : ∀ᶠ n in atTop, (∫ z in T, dens n z) < θ/2 := by
    filter_upwards [hSmallMass] with n hn
    have hSub : T ⊆ closedBall site r₁ := closedBall_subset_closedBall hrr₁
    exact (setIntegral_mono_set (hDens n).1.integrableOn
      (ae_restrict_of_forall_mem measurableSet_closedBall (fun z _ ↦ (hDens n).2 z))
      hSub.eventuallySubset).trans_lt hn
  have hSourceOpen := native_shape_interior_ball_source (hActual.shapes.shape parent)
    shift hd hAnchor.2 hr hTInterior
  have hWindowN : L ⁻¹' ball (p (Q.root parent)) 1 ∈ 𝓝 (LInv (p (Q.root parent))) := by
    apply Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (ball_mem_nhds (p (Q.root parent)) one_pos)
  obtain ⟨b,hb,hbWindow⟩ := Metric.mem_nhds_iff.1 hWindowN
  have hWindow := eventually_footprint_subset_ball hAnchor.1 hAnchor.2 hTc hb
  have hSource : ∀ᶠ n in atTop, MapsTo L (Tn n) Vsrc := by
    filter_upwards [hSourceOpen,hWindow] with n hOpenN hWindowN z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨hOpenN hy,hbWindow (hWindowN ⟨y,hy,rfl⟩)⟩
  have hTBall : ∀ᶠ n in atTop,
      Tn n = closedBall (planeRescale (c n) (d n) site) (|d n| *r) :=
    hd.mono fun n hn ↦ signed_affine_closed_ball (c n) hn site r
  have hVolEq : ∀ᶠ n in atTop, volume.real (Tn n) = (d n)^2*volume.real T := by
    filter_upwards [hd] with n hn
    have h := integral_affineFootprint hTc.measurableSet (c n) hn (fun _ ↦ (1:ℝ))
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,mul_one,one_mul,setIntegral_const,
      smul_eq_mul,mul_comm] using h
  have hVol₀ : Tendsto (fun n ↦ volume.real (Tn n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (d n)^2*volume.real T) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
        (hAnchor.2.pow 2).mul_const (volume.real T)
    exact h.congr' (Filter.Eventually.mono hVolEq (fun _ hn ↦ hn.symm))
  have hPrepare : ∀ᶠ n in atTop,
      IntegrableOn (localContinuationDensity (D' (Q.root parent)) (w n) ∘ L) (Tn n) ∧
        (∫ z in Tn n, localContinuationDensity (D' (Q.root parent)) (w n) (L z)) =
          ∫ z in T, dens n z := by
    filter_upwards [hSource,hInput.native,hd] with n hSrc hNative hn
    have hEq : EqOn (selectedShiftedBubbleDensity u P.subsequence shift n)
        (localContinuationDensity (D' (Q.root parent)) (w n) ∘ L) (Tn n) := by
      intro z hz
      exact (hNative z ⟨(hSrc hz).1,ball_subset_closedBall (hSrc hz).2⟩).2
    have hEqAE := ae_restrict_of_forall_mem (μ := volume) (hTnc n).measurableSet hEq
    refine ⟨((selected_shifted_bubble_density_control u P.subsequence shift n).1.integrableOn).congr hEqAE,?_⟩
    have hIntegral :
        (∫ z in Tn n, localContinuationDensity (D' (Q.root parent)) (w n) (L z)) =
          ∫ z in Tn n, selectedShiftedBubbleDensity u P.subsequence shift n z := by
      simpa only [Function.comp_def] using
        (setIntegral_congr_fun (hTnc n).measurableSet hEq).symm
    refine hIntegral.trans ?_
    change (∫ z in StripCompactness.affineFootprint (c n) (d n) T,
      selectedShiftedBubbleDensity u P.subsequence shift n z) = ∫ z in T, dens n z
    rw [integral_affineFootprint hTc.measurableSet (c n) hn]
    apply setIntegral_congr_fun hTc.measurableSet
    intro z _
    have hCoord : (c n+d n • z)+(shift n:ℂ) = P.center parent n+d n • z := by
      dsimp only [c]
      abel
    simp only [dens,affineDensityPullback,planeRescale,selectedShiftedBubbleDensity,hCoord]
  obtain ⟨y,hy,hyZ⟩ := finite_free_point_in_ball (P.attachment parent) site
    (show 0 < r/4 by positivity)
  have hyT : y ∈ T := ball_subset_closedBall (ball_subset_ball (by linarith : r/4 ≤ r) hy)
  have hyS : y ∈ P.domain parent := interior_subset (hTInterior hyT)
  have hyNear : dist (P.map parent y) (P.map parent site) < ε/3 :=
    mem_ball.1 (hRadius (hTRadius hyT)).2
  have hGood := ((hActual.maps parent).values.tendsto_at ⟨hyS,hyZ⟩).eventually
    (ball_mem_nhds (P.map parent y) (show 0 < ε/3 by positivity))
  refine ⟨r/4,by positivity,?_,?_⟩
  · intro z hz
    exact interior_subset (hTInterior
      (ball_subset_closedBall (ball_subset_ball (by linarith : r/4 ≤ r) hz)))
  filter_upwards [hSource,hInput.native,hd,hTBall,hPrepare,hMassT,
    hVol₀.eventually (Iio_mem_nhds (half_pos hθ)),hGood]
      with n hSrc hNative hn hBallN hPrep hMassN hVolN hGoodN
  have hEq (z : R2) (hz : z ∈ Vsrc) :
      LocalContinuationEquation (D' (Q.root parent)) (w n) z := by
    have hAt' : LInv z ∈ SO ∩ L ⁻¹' A := by
      refine ⟨?_,?_⟩
      · change (L (LInv z)).2 ∈ Ioo (0:ℝ) 1
        simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
          (show z.2 ∈ Ioo (0 : ℝ) 1 from hz.1)
      · change L (LInv z) ∈ A
        simpa only [Complex.equivRealProdCLM.apply_symm_apply] using hVA hz
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hNative _ hAt').1
  have hSmooth : ContMDiffOn IR I 3 (w n) Vsrc :=
    (((u (P.subsequence n)).compactStripShift_smooth (shift n)).of_le (by simp)).mono hVS
  have hConf' : MapsTo (w n) Vsrc (K' (Q.root parent)) := (hConf n).mono_left hVS
  have hD : 0 < |d n| := abs_pos.2 hn
  have hTotal : volume.real (Tn n) +
      (∫ z in Tn n, localContinuationDensity (D' (Q.root parent)) (w n) (L z)) < θ := by
    rw [hPrep.2]
    linarith
  have hDisk : MapsTo L (closedBall (planeRescale (c n) (d n) site) (|d n| *r)) Vsrc :=
    hBallN ▸ hSrc
  have hInt := hPrep.1
  rw [hBallN] at hInt hTotal
  have hOscN := hOsc hVsrc hVA hSmooth hConf' hEq (mul_pos hD hr) hDisk hInt hTotal
  have hSmallBall (z : ℂ) (hz : z ∈ ball site (r/4)) :
      planeRescale (c n) (d n) z ∈ ball (planeRescale (c n) (d n) site) (|d n| *r/2) := by
    rw [mem_ball,signed_affine_dist]
    have h := mul_lt_mul_of_pos_left ((mem_ball.1 hz).trans (by linarith : r/4 < r/2)) hD
    simpa only [mul_div_assoc] using h
  intro z hz
  have hClose := hOscN _ (hSmallBall z hz) _ (hSmallBall y hy)
  rw [hReadMap,hReadMap] at hClose
  have hAnchorN := mem_ball.1 hGoodN
  apply hεU
  apply mem_ball.2
  have hTri₁ := dist_triangle
    (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) d n z)
    (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) d n y)
    (P.map parent site)
  have hTri₂ := dist_triangle
    (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) d n y)
    (P.map parent y) (P.map parent site)
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_interior_whole_mark_of_no_old_descendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_interior_whole_mark_of_no_old_descendant
