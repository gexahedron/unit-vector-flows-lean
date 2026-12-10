module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailActualDefect
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompletedFredholm
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! Read full limiting feature jets of one retained spatial section. The
principal and zeroth-order potential come from its literal nonlinear
coefficients; smoothness, boundedness and their common exponential rate are
derived before applying the existing signed-end parametrix. No one-way
continuation datum or fixed choice of transition windows is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict openStrip : Measure Point)

namespace SpatialCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}

omit [FiniteDimensional ℝ E] [ProperSpace E] in
theorem stateCoefficient_limit_of_fullBackground
    (C : SpatialCoefficients (Z := Z) S)
    (out : Bool) (a : ℝ → Z) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖C.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := C.principal (a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a t, x)) 0
    (∀ t ∈ Width, a t ∈ closure (range C.background)) ∧
    ∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖C.statePrincipal (s,t) - J₀ t‖ + ‖C.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s := by
  let K := closure (range C.background)
  have hc : IsCompact K := C.background.isBounded_range.isCompact_closure
  have ha (t : ℝ) (ht : t ∈ Width) : a t ∈ K := by
    have H := hρ.const_mul B
    rw [mul_zero] at H
    have hT : Tendsto (fun s : ℝ ↦ C.background (s,t)) (tail out) (𝓝 (a t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) (hTail.mono (fun _ h ↦ h t ht)) H
    let _ : (tail out).NeBot := by
      cases out
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    exact isClosed_closure.mem_of_tendsto hT (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s,t)))
  refine ⟨ha, ?_⟩
  let G (q : Z × E) := C.principal q
  let H (q : Z × E) := C.zeroth q
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  have hG : ContDiffOn ℝ ∞ G U := C.principal_smooth
  have hH : ContDiffOn ℝ ∞ H U := C.zeroth_smooth
  let c (p : Z) := (G (p,0), (fderiv ℝ H (p,0)).comp (ContinuousLinearMap.inr ℝ Z E))
  have hInto : MapsTo (fun p : Z ↦ (p, (0 : E))) C.domain U :=
    fun p hp ↦ ⟨hp, mem_ball_self S.radius_pos⟩
  have hcC : ContDiffOn ℝ ∞ c C.domain :=
    (hG.comp (contDiffOn_id.prodMk contDiffOn_const) hInto).prodMk
      (((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
        (contDiffOn_id.prodMk contDiffOn_const) hInto).clm_comp contDiffOn_const)
  obtain ⟨D,hD,U',hU',hKU',he⟩ := exists_smoothReadout_eq_near_compact hc C.domain_open C.background_mem c hcC
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Z) R).exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  let M' := max 0 M
  refine ⟨2 * M' * B, by positivity, ?_⟩
  filter_upwards [hTail] with s hst t ht
  let p := C.background (s,t)
  have hp : p ∈ K := subset_closure (mem_range_self (s,t))
  have hq : a t ∈ K := ha t ht
  have hLp : p ∈ closedBall (0 : Z) R := mem_closedBall_zero_iff.mpr (hR p hp)
  have hLq : a t ∈ closedBall (0 : Z) R := mem_closedBall_zero_iff.mpr (hR (a t) hq)
  have hLip : ‖c p - c (a t)‖ ≤ M' * ‖p - a t‖ := by
    rw [← he (hKU' hp), ← he (hKU' hq)]
    exact (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD.differentiable (by simp) z)
      (fun z hz ↦ (hM z hz).trans (le_max_right _ _)) hLq hLp
  have hRef : fderiv ℝ (fun x : E ↦ H (a t,x)) 0 =
      (fderiv ℝ H (a t,0)).comp (ContinuousLinearMap.inr ℝ Z E) := by
    have hx : (a t,(0 : E)) ∈ U := ⟨C.background_mem hq, mem_ball_self S.radius_pos⟩
    have hd := ((hH.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hf : HasFDerivAt (fun x : E ↦ (a t,x)) (ContinuousLinearMap.inr ℝ Z E) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id 0)
    exact (hd.comp 0 hf).fderiv
  rw [C.statePotential_readout, hRef]
  change ‖(c p).1 - (c (a t)).1‖ + ‖(c p).2 - (c (a t)).2‖ ≤ _
  have hM' : 0 ≤ M' := le_max_left _ _
  have H := hLip.trans (mul_le_mul_of_nonneg_left (hst t ht) hM')
  exact (add_le_add ((norm_fst_le (c p - c (a t))).trans H)
    ((norm_snd_le (c p - c (a t))).trans H)).trans_eq (by ring)


omit [FiniteDimensional ℝ E] [ProperSpace E] in
theorem exactTimeReference
    (C : SpatialCoefficients (Z := Z) S)
    (out : Bool) (a : ℝ → Z) (ha : ContDiffOn ℝ ∞ a Width)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖C.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := C.principal (a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a t, x)) 0
    ContDiffOn ℝ ∞ J₀ Width ∧ ContDiffOn ℝ ∞ Z₀ Width ∧
      (∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
        ‖C.statePrincipal (s,t) - J₀ t‖ + ‖C.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s) ∧
      ∃ (M : Lp (Jet →L[ℝ] E) ∞ ν) (Jb Zb : ℝ), 0 ≤ Jb ∧ 0 ≤ Zb ∧
        (∀ t ∈ Width, ‖J₀ t‖ ≤ Jb ∧ ‖Z₀ t‖ ≤ Zb) ∧
        ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J₀ z.2 q.2.2 + Z₀ z.2 q.1 := by
  let J₀ (t : ℝ) : Endo := C.principal (a t, 0)
  let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a t, x)) 0
  let G (q : Z × E) := C.principal q
  let H (q : Z × E) := C.zeroth q
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  obtain ⟨hDom,hRate⟩ := C.stateCoefficient_limit_of_fullBackground out a hρ hB hTail
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (a t,(0 : E))) Width := ha.prodMk contDiffOn_const
  have hInto : MapsTo (fun t : ℝ ↦ (a t,(0 : E))) Width U :=
    fun t ht ↦ ⟨C.background_mem (hDom t ht),mem_ball_self S.radius_pos⟩
  have hG := C.principal_smooth
  have hH := C.zeroth_smooth
  have hJ : ContDiffOn ℝ ∞ J₀ Width := hG.comp hf hInto
  have hZread (t : ℝ) (ht : t ∈ Width) :
      Z₀ t = (fderiv ℝ H (a t,(0 : E))).comp (ContinuousLinearMap.inr ℝ Z E) := by
    have hD := ((hH.differentiableOn (by simp) _ (hInto ht)).differentiableAt
      (hU.mem_nhds (hInto ht))).hasFDerivAt
    have hx : HasFDerivAt (fun x : E ↦ (a t,x)) (ContinuousLinearMap.inr ℝ Z E) 0 :=
      (hasFDerivAt_const (a t) 0).prodMk (hasFDerivAt_id 0)
    exact (hD.comp 0 hx).fderiv
  have hZ : ContDiffOn ℝ ∞ Z₀ Width := (((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).comp
    hf hInto).clm_comp contDiffOn_const).congr hZread
  obtain ⟨CJ,hCJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨CZ,hCZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ.continuousOn
  let Jb := max 0 CJ
  let Zb := max 0 CZ
  have hJb (t : ℝ) (ht : t ∈ Width) : ‖J₀ t‖ ≤ Jb := (hCJ t ht).trans (le_max_right _ _)
  have hZb (t : ℝ) (ht : t ∈ Width) : ‖Z₀ t‖ ≤ Zb := (hCZ t ht).trans (le_max_right _ _)
  have hInto' : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ h ↦ Ioo_subset_Icc_self h
  obtain ⟨M,hM⟩ := exists_stripCRJetCoefficient_lp (J₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd)
    (hJ.continuousOn.comp continuous_snd.continuousOn hInto')
    (hZ.continuousOn.comp continuous_snd.continuousOn hInto')
    (fun z hz ↦ hJb z.2 (hInto' hz)) (fun z hz ↦ hZb z.2 (hInto' hz))
  exact ⟨hJ,hZ,hRate,M,Jb,Zb,le_max_left _ _,le_max_left _ _,fun t ht ↦ ⟨hJb t ht,hZb t ht⟩,hM⟩


omit [ProperSpace E] in
theorem exists_actualSignedEndFrame_with_covariantDefect
    (C : SpatialCoefficients (Z := Z) S)
    (positive : Bool) {r : ℝ} (hr : 0 < r)
    (β : ℝ → Z) (hβ : ContDiffOn ℝ ∞ β Width)
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|))
    (Q : Bool → ℝ → Submodule ℝ E)
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = planes b s)
    (hQ : ∀ b s, (ProjEnd b).range = Q b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ b v, ProjEnd b (ProjEnd b v) = ProjEnd b v)
    (hRate : ∀ b, ∃ A > (0 : ℝ), ∀ᶠ s in tail positive,
      ‖Proj b s - ProjEnd b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hInv : ∀ M₀ : Lp (Jet →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + C.principal (β z.2, 0) q.2.2 +
          fderiv ℝ (fun x : E ↦ C.zeroth (β z.2, x)) 0 q.1) →
      (stripJetOperator 0 Q 4 (stripDirectionalSymbol M₀ (if positive then δ else -δ))).IsInvertible) :
    ∃ F : SignedContinuationTimeEndFrame positive (if positive then δ else -δ) r planes C.statePrincipal,
      ∃ B' ≥ (0 : ℝ), ∀ z ∈ ({z | F.depth < signedStripTailLength (!positive) z} ∩ openStrip),
        ‖stripFibreCRCorrection F.intoModel F.principal C.statePotential F.potential z‖ ≤
          B' * Real.exp (-r * |z.1|) ∧
        ‖stripFibreCRCorrection F.outOfModel C.statePrincipal F.potential C.statePotential z‖ ≤
          B' * Real.exp (-r * |z.1|) := by
  let J₀ (t : ℝ) := C.principal (β t,0)
  let Z₀ (t : ℝ) := fderiv ℝ (fun x : E ↦ C.zeroth (β t,x)) 0
  let μ (s : ℝ) := Real.exp (-r * |s|)
  have hμ : Tendsto μ (tail positive) (𝓝 0) := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨hJ₀,hZ₀,⟨A,hA,hCoeff⟩,M₀,Jb,Zb,hJb,hZb,hB₀,hM⟩ :=
    C.exactTimeReference positive β hβ hμ hB hTail
  obtain ⟨Jmax,Zmax,hJm,hZm,hBounds⟩ := C.exists_stateCoefficient_bound
  have hWidth : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hPos : ContinuousOn C.statePrincipal openStrip :=
    C.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hJ : ContinuousOn (J₀ ∘ Prod.snd) openStrip :=
    hJ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hZ : ContinuousOn (Z₀ ∘ Prod.snd) openStrip :=
    hZ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hCoeffJ (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖C.statePrincipal (s,t) - J₀ t‖ ≤ ε := by
    have H := hμ.const_mul A
    rw [mul_zero] at H
    filter_upwards [hCoeff,H.eventually (Iic_mem_nhds hε)] with s hS he t ht
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))).trans he
  have hZRate : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1, ‖C.statePotential (s,t) - Z₀ t‖ ≤ A * μ s := by
    filter_upwards [hCoeff] with s hS t ht
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))
  obtain ⟨depth,hDepth⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _ hZRate
  obtain ⟨F,_,hFZ,hFdepth⟩ := exists_signedContinuationTimeEndFrame positive (if positive then δ else -δ)
    depth hr planes Q C.statePrincipal (J₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd) Proj ProjEnd hP hQ hPi hQi hProj hRate
    hPos hJ hZ ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Jb,hJb,fun z hz ↦ (hB₀ z.2 (hWidth hz)).1⟩
    hCoeffJ M₀ hM (hInv M₀ hM)
  refine ⟨F,F.covariantDefect_of_actualPotential C.statePotential
    ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Zmax,hZm,fun z _ ↦ (hBounds z).2⟩
    ⟨Zb,hZb,fun z hz ↦ ?_⟩ hA (fun z hz ↦ ?_)⟩
  · rw [hFZ]
    exact (hB₀ z.2 (hWidth hz)).2
  · rw [hFZ]
    exact hDepth z (hFdepth.trans_lt hz.1) z.2 hz.2


theorem stateOperator_isFredholm_of_actualNormalizedEnds
    (C : SpatialCoefficients (Z := Z) S)
    (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (form : Point → SymplecticForm E) (J : Point → AlmostComplexStructure E)
    (hPrincipal : ∀ z ∈ JainFirst.Floer.closedStrip, C.statePrincipal z = stripAlmostComplexPrincipal J z)
    (hComp : ∀ z ∈ JainFirst.Floer.closedStrip, (form z).Compatible (J z))
    (hLag : ∀ b s, (form (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (planes b s))
    (β : Bool → ℝ → Z) (hβ : ∀ p, ContDiffOn ℝ ∞ (β p) Width)
    (hTail : ∀ p, ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width, ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hP : ∀ b s, (Proj b s).range = planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ p b v, ProjEnd p b (ProjEnd p b v) = ProjEnd p b v)
    (hRate : ∀ p b, ∃ A > (0 : ℝ), ∀ᶠ s in tail p,
      ‖Proj b s - ProjEnd p b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hEnd : ∀ p,
      NormalizedEndAttachment δ (ProjEnd p false).range (ProjEnd p true).range
        (fun t ↦ C.principal (β p t, 0))
        (fun t ↦ fderiv ℝ (fun x : E ↦ C.zeroth (β p t, x)) 0)) : C.stateOperator.IsFredholm := by
  classical
  let Jp := stripAlmostComplexPrincipal J
  have hJp (z : Point) (hz : z ∈ JainFirst.Floer.closedStrip) : C.statePrincipal z = Jp z := hPrincipal z hz
  have hF (p : Bool) :
      ∃ F : SignedContinuationTimeEndFrame p (if p then δ else -δ) r planes C.statePrincipal,
        ∃ B ≥ (0 : ℝ), ∀ z ∈ ({z | F.depth < signedStripTailLength (!p) z} ∩ openStrip),
          ‖stripFibreCRCorrection F.intoModel F.principal C.statePotential F.potential z‖ ≤ B * Real.exp (-r * |z.1|) ∧
          ‖stripFibreCRCorrection F.outOfModel C.statePrincipal F.potential C.statePotential z‖ ≤ B * Real.exp (-r * |z.1|) := by
    obtain ⟨B,hB,hT⟩ := hTail p
    let Q (b : Bool) (_ : ℝ) := (ProjEnd p b).range
    have hQ (b : Bool) (s : ℝ) : (ProjEnd p b).range = Q b s := rfl
    have hJt : ContDiffOn ℝ ∞ (fun t ↦ C.principal (β p t,0)) Width :=
      (C.exactTimeReference p (β p) (hβ p)
        (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr p) hB hT).1
    exact C.exists_actualSignedEndFrame_with_covariantDefect p hr (β p) (hβ p) hB hT Q
      Proj (ProjEnd p) hProj hP hQ hPi (hQi p) (hRate p) (fun M hM ↦ by
        have hQ' : (fun b (_ : ℝ) ↦ if b = true then (ProjEnd p true).range else (ProjEnd p false).range) = Q := by
          funext b s
          cases b <;> rfl
        rw [← hQ']
        exact (hEnd p).signedInvertible hδ p hJt M hM)
  choose F hCov using hF
  let F' (p : Bool) := (F p).retargetPrincipalOnClosed hJp
  have hCov' (p : Bool) : ∃ B ≥ (0 : ℝ), ∀ z ∈
      ({z | (F' p).depth < signedStripTailLength (!p) z} ∩ openStrip),
      ‖stripFibreCRCorrection (F' p).intoModel (F' p).principal C.statePotential (F' p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F' p).outOfModel Jp (F' p).potential C.statePotential z‖ ≤
        B * Real.exp (-r * |z.1|) := by
    obtain ⟨B,hB,h⟩ := hCov p
    refine ⟨B,hB,fun z hz ↦ ?_⟩
    have he := h z hz
    change ‖stripFibreCRCorrection (F p).intoModel (F p).principal C.statePotential (F p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F p).outOfModel Jp (F p).potential C.statePotential z‖ ≤ B * Real.exp (-r * |z.1|)
    have H := hJp z (Ioo_subset_Icc_self hz.2)
    exact ⟨he.1, by
      simpa only [stripFibreCRCorrection, H] using he.2⟩
  exact C.stateOperator_isFredholm_of_signedEnds hδ form J hPrincipal hComp hLag
    Proj hProj hP hr F' hCov'

end SpatialCoefficients

end JainFirst.Unconditional.RelativeContinuationFredholm
