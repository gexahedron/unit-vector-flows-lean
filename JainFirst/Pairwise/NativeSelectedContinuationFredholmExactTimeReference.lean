module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCoefficientTail
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-! The exact full limiting feature jet gives the actual bounded time
symbol, with both smooth coefficient profiles and an unchanged rate.
This builds the operator's data before spectral invertibility. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict openStrip : Measure Point)

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem exactTimeReference
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (out : Bool) (a : ℝ → Z) (ha : ContDiffOn ℝ ∞ a Width)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail out) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail out, ∀ t ∈ Width, ‖C.background (s,t) - a t‖ ≤ B * ρ s) :
    let J₀ (t : ℝ) : Endo := C.principal (a₀, a t, 0)
    let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a₀, a t, x)) 0
    ContDiffOn ℝ ∞ J₀ Width ∧ ContDiffOn ℝ ∞ Z₀ Width ∧
      (∃ B' ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
        ‖C.statePrincipal (s,t) - J₀ t‖ + ‖C.statePotential (s,t) - Z₀ t‖ ≤ B' * ρ s) ∧
      ∃ (M : Lp (Jet →L[ℝ] E) ∞ ν) (Jb Zb : ℝ), 0 ≤ Jb ∧ 0 ≤ Zb ∧
        (∀ t ∈ Width, ‖J₀ t‖ ≤ Jb ∧ ‖Z₀ t‖ ≤ Zb) ∧
        ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J₀ z.2 q.2.2 + Z₀ z.2 q.1 := by
  let J₀ (t : ℝ) : Endo := C.principal (a₀, a t, 0)
  let Z₀ (t : ℝ) : Endo := fderiv ℝ (fun x : E ↦ C.zeroth (a₀, a t, x)) 0
  let G (q : Z × E) := C.principal (a₀,q)
  let H (q : Z × E) := C.zeroth (a₀,q)
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  obtain ⟨hDom,hRate⟩ := C.stateCoefficient_limit_of_fullBackground out a hρ hB hTail
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (a t,(0 : E))) Width := ha.prodMk contDiffOn_const
  have hInto : MapsTo (fun t : ℝ ↦ (a t,(0 : E))) Width U :=
    fun t ht ↦ ⟨C.background_mem (hDom t ht),mem_ball_self S.radius_pos⟩
  have hG := contDiffOn_coeff_freeze a₀ C.principal_smooth
  have hH := contDiffOn_coeff_freeze a₀ C.zeroth_smooth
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

end ContinuationSectionCoefficients
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
