module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentReadback
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommon
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentRayReadout
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! Exact real rays of the already selected old compactified boundary
charts. They read the original parent at a filled finite mark and the
original child payload at infinity; convergence is used only away from
actual finite collapsed points, not asserted at them. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction ContinuationCentralEquationPassage
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}

theorem FrozenPayloadOnChart.continuousOn_affine
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M} {v : ℂ → M} {S : Set ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v S) : ContinuousOn v S := by
  have h (b : NativeFrozenBubblePayload D' p lo hi) : ContinuousOn b.affineMap b.affineDomain := by
    cases b with
    | sphere s hn hp =>
      exact (s.property.1.continuous.comp OnePoint.continuous_coe).continuousOn
    | disc top hp d hn ha =>
      refine d.val.smooth.continuousOn.comp (f := fun z : ℂ ↦ (z-Complex.I)/(z+Complex.I)) ?_ ?_
      · intro z hz
        exact ((continuousAt_id.sub continuousAt_const).div
          (continuousAt_id.add continuousAt_const) (add_I_ne_zero_of_im_nonneg hz)).continuousWithinAt
      · intro z hz
        exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz).1
  have hDom : S ⊆ T.payload.affineDomain := fun z hz ↦
    Eq.mp (congrArg (fun s : Set ℂ ↦ z ∈ s) T.domain) hz
  exact ((h T.payload).mono hDom).congr (fun z hz ↦ (T.readback hz).symm)

theorem FrozenPayloadOnChart.real_affine_value_mem_boundary
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M} {v : ℂ → M}
    (T : FrozenPayloadOnChart D' p lo hi K v HP)
    {top : Bool} (hp : p.2 = if top then 1 else 0) {z : ℂ} (hz : z.im = 0) :
    v z ∈ if top then hi else lo := by
  have hzH : z ∈ HP := by
    change 0 ≤ z.im
    simp [hz]
  rw [← T.readback hzH]
  have hD := T.domain
  generalize hb : T.payload = payload at hD ⊢
  cases payload with
  | sphere s hn hr =>
    have hm : (-Complex.I) ∈ HP := by
      change HP = univ at hD
      rw [hD]
      exact mem_univ _
    change 0 ≤ (-Complex.I).im at hm
    simp at hm
    linarith only [hm]
  | disc upper hu d hn hr =>
    have he : top = upper := by
      cases top <;> cases upper <;> simp_all
    subst upper
    have hzR : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using hz.symm
    change d.val ((z-Complex.I)/(z+Complex.I)) ∈ if top then hi else lo
    apply d.val.boundary
    change (z-Complex.I)/(z+Complex.I) ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← hzR, norm_div]
    exact norm_sub_I_div_norm_add_I_ofReal z.re

theorem signed_boundary_sample_original (top : Bool) (p : R2) (shift : ℝ) (c : ℂ)
    (ρ t : ℝ) :
    LInv (boundarySourceAffine top p (c + ((ρ*t : ℝ) : ℂ))) + (shift : ℂ) =
      (LInv (boundarySourceAffine top p c) + (shift:ℂ)) +
        (((if top then -ρ else ρ)*t : ℝ) : ℂ) := by
  have h := congrFun (boundarySourceAffine_comp_planeRescale top p c ρ) (t:ℂ)
  simp only [Function.comp_apply,planeRescale,Complex.real_smul] at h
  rw [Complex.ofReal_mul,h,ContinuousLinearEquiv.symm_apply_apply,Complex.ofReal_mul]
  abel

theorem signed_boundary_sample_window_original (top : Bool) (p : R2) (shift : ℝ)
    (c : ℂ) (ρ t : ℝ) :
    boundarySourceAffine top p (c+((ρ*t:ℝ):ℂ)) + (shift,0) =
      L ((LInv (boundarySourceAffine top p c)+(shift:ℂ))+
        (((if top then -ρ else ρ)*t:ℝ):ℂ)) := by
  calc
    _ = L (LInv (boundarySourceAffine top p (c+((ρ*t:ℝ):ℂ)))+(shift:ℂ)) := by
      rw [map_add,ContinuousLinearEquiv.apply_symm_apply]
      rfl
    _ = _ := congrArg L (signed_boundary_sample_original top p shift c ρ t)

theorem packed_boundary_parent_real_ray
    {c a : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {F : Finset ℂ} {q : ℂ}
    (hVal : NativePhysicalAffineMapReadback u σ a r v HP F)
    (hC : ∀ᶠ n in atTop, (c n).im = (a n).im)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hq : q.im = 0)
    (hRel : Tendsto (fun n ↦ (c n-a n)/(r n:ℂ)) atTop (𝓝 q)) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀,
      Tendsto (fun n ↦ stripMap (u (σ n)).map (L (c n + ((r n*t : ℝ) : ℂ))))
        atTop (𝓝 (v (q+(t:ℂ)))) := by
  classical
  have hqC : q ∈ (↑(F.erase q) : Set ℂ)ᶜ := by simp
  obtain ⟨t₀,ht₀,hBall⟩ := Metric.mem_nhds_iff.1 ((F.erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds hqC)
  refine ⟨t₀,ht₀,?_⟩
  intro t ht
  let U := HP \ (F : Set ℂ)
  have hz : q+(t:ℂ) ∈ U := by
    refine ⟨?_,?_⟩
    · change 0 ≤ (q+(t:ℂ)).im
      simp [hq]
    · intro hF
      have hN : q+(t:ℂ) ≠ q := by
        intro he
        have h := congrArg Complex.re he
        simp only [Complex.add_re,Complex.ofReal_re] at h
        linarith [ht.1]
      apply hBall (show q+(t:ℂ) ∈ ball q t₀ by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
        exact ht.2)
      exact Finset.mem_erase.2 ⟨hN,hF⟩
  let hT (n : ℕ) := (c n-a n)/(r n:ℂ)+(t:ℂ)
  have hTo : Tendsto hT atTop (𝓝 (q+(t:ℂ))) := hRel.add_const _
  have hGood : ∀ᶠ n in atTop, hT n ∈ U := by
    filter_upwards [hTo.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2),hC] with n hn hi
    refine ⟨?_,hn⟩
    change 0 ≤ ((c n-a n)/(r n:ℂ)+(t:ℂ)).im
    simp [Complex.div_im,hi]
  have hTU : Tendsto hT atTop (𝓝[U] (q+(t:ℂ))) := tendsto_nhdsWithin_iff.2 ⟨hTo,hGood⟩
  have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hVal.values
    (hVal.smooth.continuousOn _ hz)
  have hs := h.comp (tendsto_id.prodMk hTU)
  apply hs.congr'
  filter_upwards [hr] with n hn
  change nativeOriginalPhysicalAffineMap u σ a r n (hT n) =
    stripMap (u (σ n)).map (L (c n+((r n*t:ℝ):ℂ)))
  unfold nativeOriginalPhysicalAffineMap
  apply congrArg (stripMap (u (σ n)).map ∘ L)
  dsimp only [hT]
  exact planeRescale_at_drifting_center _ _ hn _

theorem packed_boundary_parent_signed_ray_to_filled_mark
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M} {v : ℂ → M} {F : Finset ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v HP)
    {top : Bool} (hp : p.2 = if top then 1 else 0) (shift : ℕ → ℝ)
    {c a : ℕ → ℂ} {r ρ : ℕ → ℝ} {q : ℂ}
    (hVal : NativePhysicalAffineMapReadback u σ a r v HP F)
    (hC : ∀ᶠ n in atTop, (LInv (boundarySourceAffine top p (c n)) + (shift n:ℂ)).im = (a n).im)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hSign : ∀ᶠ n in atTop, (if top then -ρ n else ρ n) = r n)
    (hq : q.im = 0)
    (hRel : Tendsto (fun n ↦ (LInv (boundarySourceAffine top p (c n)) +
      (shift n:ℂ)-a n)/(r n:ℂ)) atTop (𝓝 q)) :
    v q ∈ (if top then hi else lo) ∧
    Tendsto (fun t : ℝ ↦ v (q+(t:ℂ))) (𝓝[>] 0) (𝓝 (v q)) ∧
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (c n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (v (q+(t:ℂ)))) := by
  refine ⟨T.real_affine_value_mem_boundary hp hq,?_,?_⟩
  · have hqH : q ∈ HP := by change 0 ≤ q.im; simp [hq]
    apply (T.continuousOn_affine q hqH).tendsto.comp
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall fun t ↦ ?_⟩
    · have hCont : Continuous (fun t : ℝ ↦ q+(t:ℂ)) := continuous_const.add continuous_ofReal
      simpa only [Complex.ofReal_zero,add_zero] using
        (hCont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · change 0 ≤ (q+(t:ℂ)).im
      simp [hq]
  · obtain ⟨t₀,ht₀,hRay⟩ := packed_boundary_parent_real_ray hVal hC hr hq hRel
    refine ⟨t₀,ht₀,fun t ht ↦ (hRay t ht).congr' ?_⟩
    filter_upwards [hSign] with n hn
    rw [selectedBubbleWindowMap_eq,signed_boundary_sample_window_original,hn]

theorem packed_boundary_child_real_ray
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {F : Finset ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v HP)
    (hVal : NativePhysicalAffineMapReadback u σ c r v HP F) :
    Tendsto (fun t : ℝ ↦ v (t:ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      Tendsto (fun n ↦ stripMap (u (σ n)).map (L (c n+((r n*R:ℝ):ℂ)))) atTop (𝓝 (v (R:ℂ))) := by
  have hMark : Tendsto v (cobounded ℂ ⊓ 𝓟 HP) (𝓝 T.payload.attachmentValue) := by
    have hh := T.mark
    have hd := T.domain
    generalize hb : T.payload = payload at hh hd ⊢
    cases payload with
    | sphere s hn hp =>
      have hm : (-Complex.I) ∈ HP := by
        change HP = univ at hd
        rw [hd]
        exact mem_univ _
      change 0 ≤ (-Complex.I).im at hm
      simp at hm
      linarith only [hm]
    | disc top hp d hn hpos => exact hh
  refine ⟨hMark.comp compact_neck_real_ray_halfPlane,?_⟩
  obtain ⟨_,_,R₀,_,_,hLarge⟩ := finite_old_lens_clean_positive_real_rays F
  refine ⟨R₀,fun R hR ↦ ?_⟩
  have hSite : (R : ℂ) ∈ HP \ (F : Set ℂ) :=
    ⟨by change 0 ≤ (R:ℂ).im; simp,hLarge R hR⟩
  simpa only [nativeOriginalPhysicalAffineMap,planeRescale,Complex.real_smul,Complex.ofReal_mul] using
    hVal.values.tendsto_at hSite

theorem packed_boundary_child_signed_ray_to_infinity
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M}
    {c c₀ : ℕ → ℂ} {r ε : ℕ → ℝ} {v : ℂ → M} {F : Finset ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v HP)
    (hVal : NativePhysicalAffineMapReadback u σ c r v HP F)
    (top : Bool) (shift : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, LInv (boundarySourceAffine top p (c₀ n))+(shift n:ℂ) = c n)
    (hSign : ∀ᶠ n in atTop, (if top then -ε n else ε n) = r n) :
    Tendsto (fun t : ℝ ↦ v (t:ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top p (c₀ n+((ε n*R:ℝ):ℂ)))) atTop (𝓝 (v (R:ℂ))) := by
  obtain ⟨hInf,R₀,hRay⟩ := packed_boundary_child_real_ray T hVal
  refine ⟨hInf,R₀,fun R hR ↦ (hRay R hR).congr' ?_⟩
  filter_upwards [hC,hSign] with n hn hs
  rw [selectedBubbleWindowMap_eq,signed_boundary_sample_window_original,hn,hs]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_boundary_parent_real_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_boundary_parent_real_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_real_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_real_ray


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_boundary_parent_signed_ray_to_filled_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_boundary_parent_signed_ray_to_filled_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_signed_ray_to_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_signed_ray_to_infinity
