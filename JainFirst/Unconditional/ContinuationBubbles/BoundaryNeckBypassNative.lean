module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassConstant
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeCutoff
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableAffine
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! The clean tests of a contaminated signed lens carry the exact
original continuation density. Pulling back through the real upper or
lower edge gauge preserves the common literal edge limit; its signed
source area tends to zero independently of the paid old bubbles. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_common_native_signed_boundary_neck_bypass_value
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic) (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V n))
    (hvK : ∀ n, MapsTo (v n) (closedStrip ∩ V n) K)
    (hEq : ∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D (v n) z)
    (hTrace : ∀ n z, z ∈ V n → z.2 = s.2 → G.symm (z,v n z) ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F₀ : Finset ℂ) {x : ℂ} (hx : x ∈ HP \ (↑F₀ : Set ℂ)) (hxR : x.im = 0)
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z)) :
    let B := boundarySourceAffine upper s
    let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
    (∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) →
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T (O n)) →
    (∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in affineFootprint (c n) (d n) T,g n z) atTop (𝓝 0)) →
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧ q ∈ K ∧ G.symm (s,q) ∈ range j ∧
      ∀ z ∈ HP \ (↑F₀ : Set ℂ),
        Tendsto (fun n ↦ v (σ n) (B (planeRescale (c (σ n)) (d (σ n)) z))) atTop (𝓝 q) := by
  classical
  dsimp only
  let B := boundarySourceAffine upper s
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
  let S (n : ℕ) := HP ∩ O n
  let raw (n : ℕ) := (fun z ↦ G.symm (z,v n z)) ∘ B
  let cut (n : ℕ) := (S n).indicator (boundaryAreaDensity Ω (raw n) HP)
  let Kg := G.symm '' (A ×ˢ K)
  let Jg := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure Jg U
  let KU : Set U := Subtype.val ⁻¹' Kg
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  let eU := e ∘ (Subtype.val : U → R2 × M)
  let base : U := ⟨G.symm (s,p),hUK ⟨(s,p),⟨hsA,hp⟩,rfl⟩⟩
  let a (n : ℕ) := planeRescale (c n) (d n)
  let C := HP \ (↑F₀ : Set ℂ)
  intro hEx hVoid
  have hKC : IsCompact Kg := (hA.prod hK).image G.symm.contMDiff.continuous
  have hKUim : (Subtype.val : U → R2 × M) '' KU = Kg := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩; exact hw
    · intro hz; exact ⟨⟨z,hUK hz⟩,hz,rfl⟩
  have hKUC : IsCompact KU := IsEmbedding.subtypeVal.isCompact_iff.2 (hKUim ▸ hKC)
  have hRange : range jU = (Subtype.val : U → R2 × M) ⁻¹' range j := openGraphLabel_range ..
  have hO1 (n : ℕ) : O n ⊆ {z : ℂ | z.im < 1} := by
    intro z hz
    exact (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hz.1))
  have hBint (n : ℕ) (z : ℂ) (hz : z ∈ O n) (hi : 0 < z.im) : B z ∈ openStrip ∩ V n :=
    ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl hz.1 hi,hz.2⟩
  have hSmeas (n : ℕ) : MeasurableSet (S n) :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
      (isOpen_ball.inter ((hV n).preimage (boundarySourceAffine_smooth upper s).continuous)).measurableSet
  have hMae (n : ℕ) : g n =ᵐ[volume.restrict (S n)] localContinuationDensity D (v n) ∘ B := by
    filter_upwards [ae_restrict_mem (hSmeas n),
      ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero] with z hz hzi
    exact hRead n z (hBint n z hz.2 (lt_of_le_of_ne hz.1 hzi.symm))
  obtain ⟨Cg,hCg,_Cb,_hCb,hCut⟩ := exists_signed_native_gauged_comparable_cutoff hf D G Ω U hT hA hK hUK upper hs
  have hRaw (n : ℕ) := hCut (hV n) (hVA n) (hv n) (hvK n) (hEq n) ((hg n).integrableOn.congr (hMae n))
  have hRawlift (n : ℕ) :
      ∃ w : ℂ → U, ContMDiffOn IC IG ∞ w (S n) ∧ EqOn (Subtype.val ∘ w) (raw n) (S n) ∧
        (∀ z ∈ S n, mfderivWithin IC IG w HP z Complex.I =
          JU (w z) (mfderivWithin IC IG w HP z (1 : ℂ))) ∧
        (∀ z ∈ O n, 0 < z.im → boundaryAreaDensity ΩU w HP z = boundaryAreaDensity Ω (raw n) HP z) := by
    obtain ⟨hOp,hSm,hKmap,hCR,_,_,_,_,_⟩ := hRaw n
    exact exists_open_boundary_graph_window_lift (form := Ω) (J := Jg) U base hOp (hO1 n) hSm
      (fun _ hz ↦ hUK (hKmap hz)) (fun z hz hi ↦ by
        have h := hCR z ⟨hi.le,hz⟩
        rw [mfderivWithin_of_mem_nhds (mem_of_superset
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi) (fun _ (h : 0 < _) ↦ h.le))] at h
        exact h)
  choose w hW hVal hWCR hWArea using hRawlift
  have hWK (n : ℕ) : MapsTo (w n) (S n) KU := by
    intro z hz
    change (w n z : R2 × M) ∈ Kg
    rw [show (w n z : R2 × M) = raw n z from hVal n hz]
    exact (hRaw n).2.2.1 hz
  have hWT (n : ℕ) (z : ℂ) (hz : z ∈ O n) (hi : z.im = 0) : w n z ∈ range jU := by
    rw [hRange]
    change (w n z : R2 × M) ∈ range j
    rw [show (w n z : R2 × M) = raw n z from hVal n ⟨hi.ge,hz⟩]
    exact hTrace n _ hz.2 (boundarySourceAffine_trace upper s hi)
  let O' (n : ℕ) := a n ⁻¹' O n
  let W (n : ℕ) := w n ∘ a n
  have hAff (n : ℕ) := boundary_comparable_affine_window_data (form := ΩU)
    (hRaw n).1 (hW n) (hWCR n) (hWT n) (hWK n) (hcR n) (hd n)
  have hAHP (n : ℕ) (z : ℂ) : (a n z).im = d n*z.im := by
    simp only [a,planeRescale,add_im,Complex.smul_im,smul_eq_mul,hcR,zero_add]
  have hGraphVoid (T : Set ℂ) (hTc : IsCompact T) (hTC : T ⊆ C) :
      Tendsto (fun n ↦ ∫ z in T,boundaryAreaDensity ΩU (W n) HP z) atTop (𝓝 0) := by
    have hVol (n : ℕ) : volume.real (affineFootprint (c n) (d n) T) = (d n)^2*volume.real T := by
      have h := integral_affineFootprint hTc.measurableSet (c n) (hd n).ne' (fun _ ↦ (1:ℝ))
      simpa only [mul_one,one_mul,setIntegral_const,smul_eq_mul,mul_comm] using h
    have hLIM : Tendsto (fun n ↦ Cg*((d n)^2*volume.real T +
        ∫ z in affineFootprint (c n) (d n) T,g n z)) atTop (𝓝 0) := by
      simpa only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero] using
        (((hd₀.pow 2).mul_const (volume.real T)).add (hVoid T hTc hTC)).const_mul Cg
    apply squeeze_zero' ?_ ?_ hLIM
    · filter_upwards [hEx T hTc hTC] with n hn
      exact setIntegral_nonneg hTc.measurableSet (fun z hz ↦ boundary_neck_area_nonneg
        (restrictGraphStructure_tame U (fun t ht b hb ↦ hT ht b hb)) ((hAff n).2.2.2.2.1 z ⟨(hTC hz).1,hn hz⟩))
    · filter_upwards [hEx T hTc hTC] with n hn
      let Q := affineFootprint (c n) (d n) T
      have hQc : IsCompact Q := isCompact_affineFootprint hTc _ _
      have hQS : Q ⊆ S n := by
        rintro _ ⟨z,hz,rfl⟩
        change a n z ∈ S n
        exact ⟨by change 0 ≤ (a n z).im; rw [hAHP]; exact mul_nonneg (hd n).le (hTC hz).1,hn hz⟩
      have hMassEq : (∫ z in T,boundaryAreaDensity ΩU (W n) HP z) = ∫ z in Q,cut n z := by
        rw [integral_affineFootprint hTc.measurableSet (c n) (hd n).ne' (cut n)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hTc.measurableSet,
          ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero] with z hz hi
        have hzHp := (hTC hz).1
        have hpos : 0 < (a n z).im := by rw [hAHP]; exact mul_pos (hd n) (lt_of_le_of_ne hzHp hi.symm)
        have hE := (hAff n).2.2.2.2.2 (show z ∈ HP ∩ O' n from ⟨hzHp,hn hz⟩)
        change boundaryAreaDensity ΩU (W n) HP z = (d n)^2*cut n (a n z)
        change boundaryAreaDensity ΩU (W n) HP z = (d n)^2*boundaryAreaDensity ΩU (w n) HP (a n z) at hE
        have hCutEq : cut n (a n z) = boundaryAreaDensity Ω (raw n) HP (a n z) :=
          (hRaw n).2.2.2.2.1 (hQS ⟨z,hz,rfl⟩)
        exact hE.trans (congrArg (fun r ↦ (d n)^2*r) ((hWArea n _ (hn hz) hpos).trans hCutEq.symm))
      have hG := ((hRaw n).2.2.2.2.2.2.2.2 Q hQc.measurableSet hQS).2
      have hEqG : (∫ z in Q,g n z) = ∫ z in Q,localContinuationDensity D (v n) (B z) :=
        integral_congr_ae ((hMae n).filter_mono (ae_mono (Measure.restrict_mono_set volume hQS)))
      rw [← hEqG,hVol n] at hG
      exact hMassEq ▸ hG
  obtain ⟨σ,q,hσ,hq,hqj,hLens⟩ := exists_common_boundary_neck_bypass_value
    (hω.mpullback_subtype_val U) (restrictGraphStructure_tame U (fun t ht b hb ↦ hT ht b hb))
    (openGraphLabel_isLagrangian U hω.isNondegenerate hL)
    (openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hLC)
    (he.isEmbedding.comp IsEmbedding.subtypeVal) (he.contMDiff.comp contMDiff_subtype_val) hKUC F₀ hx hxR
    (fun n ↦ (hAff n).1) hEx (fun n ↦ ((hAff n).2.1).of_le (by simp)) (fun n ↦ (hAff n).2.2.1)
    (fun n ↦ (hAff n).2.2.2.2.1) (fun n ↦ (hAff n).2.2.2.1) hGraphVoid
  have hRawVal (z : ℂ) (hz : z ∈ C) :
      Tendsto (fun n ↦ raw (σ n) (a (σ n) z)) atTop (𝓝 (q : R2 × M)) := by
    refine ((continuous_subtype_val.tendsto q).comp (hLens z hz)).congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (hEx {z} isCompact_singleton (singleton_subset_iff.2 hz))] with n hn
    exact hVal (σ n) ⟨by change 0 ≤ (a (σ n) z).im; rw [hAHP]; exact mul_nonneg (hd _).le hz.1,
      hn (mem_singleton _)⟩
  have hAx : Tendsto (fun n ↦ a n x) atTop (𝓝 0) := by
    have hD : Tendsto (fun n ↦ d n • x) atTop (𝓝 (0 : ℂ)) := by
      simpa only [zero_smul] using hd₀.smul_const x
    simpa only [a,planeRescale,add_zero] using hc.add hD
  have hBx : Tendsto (fun n ↦ B (a (σ n) x)) atTop (𝓝 s) := by
    simpa only [B,boundarySourceAffine_zero,Function.comp_def] using
      (((boundarySourceAffine_smooth upper s).continuous.tendsto 0).comp hAx).comp hσ.tendsto_atTop
  have hGx : Tendsto (fun n ↦ B (a (σ n) x)) atTop (𝓝 (G (q : R2 × M)).1) := by
    apply (((continuous_fst.comp G.contMDiff.continuous).tendsto (q : R2 × M)).comp
      (hRawVal x hx)).congr'
    exact Eventually.of_forall fun n ↦ congrArg Prod.fst (G.apply_symm_apply _)
  let q₀ := (G (q : R2 × M)).2
  have hQxy : G (q : R2 × M) = (s,q₀) := Prod.ext (tendsto_nhds_unique hGx hBx) rfl
  have hq₀ : q₀ ∈ K := by
    obtain ⟨z,hz,hzq⟩ := (show (q : R2 × M) ∈ Kg from hq)
    have hEqz := congrArg G hzq
    rw [G.apply_symm_apply] at hEqz
    change (G (q : R2 × M)).2 ∈ K
    rw [← congrArg Prod.snd hEqz]
    exact hz.2
  have hQL : G.symm (s,q₀) ∈ range j := by
    rw [← hQxy,G.symm_apply_apply]
    rw [hRange] at hqj
    exact hqj
  refine ⟨σ,q₀,hσ,hq₀,hQL,fun z hz ↦ ?_⟩
  apply (((continuous_snd.comp G.contMDiff.continuous).tendsto (q : R2 × M)).comp
    (hRawVal z hz)).congr'
  exact Eventually.of_forall fun n ↦ congrArg Prod.snd (G.apply_symm_apply _)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_signed_boundary_neck_bypass_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_signed_boundary_neck_bypass_value
