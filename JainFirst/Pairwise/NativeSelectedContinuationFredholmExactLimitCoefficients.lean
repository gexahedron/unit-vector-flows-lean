module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! The retained finite coefficients and an independently presented
physical readout agree on the same actual strip, hence also at every
limiting end feature where that physical readout is genuinely defined.
This transfers the *nonlinear* coefficients near displacement zero,
so fixed-state derivatives are not inferred by differentiating a
pointwise coefficient limit. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

variable {E H M X A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [ProperSpace (X × ((ℝ × ℝ) →L[ℝ] X))]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (X × (Point →L[ℝ] X))

omit [FiniteDimensional ℝ X] in
theorem ContinuationSectionCoefficients.limit_eq_exact_physicalReadout
    (S : SpatialStripTube I (M := M) δ planes)
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (hω : form.IsNondegenerate) (a₀ : HilbertParameters)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (hClockSmooth : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hclock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength 1 z.1, z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius, q (χ z, x) = i (S.tube (z,x)))
    (hbg : ∀ z ∈ closedStrip, C.background z = (χ z, fderivWithin ℝ χ closedStrip z))
    {l : Filter ℝ} [l.NeBot] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (β : Jet)
    (hβ : Tendsto (fun s ↦ C.background (s,t)) l (𝓝 β))
    (hOK : (β, (0 : E)) ∈ NativeSelectedContinuationSection.domain q U) :
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let V := selectedContinuationAmbientHamiltonian i normalize family
    C.principal (a₀, β, 0) = NativeSelectedContinuationSection.principal q clock J (a₀, β, 0) ∧
      fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β, x)) 0 =
        fderiv ℝ (fun x : E ↦ NativeSelectedContinuationSection.zeroth q clock J V (a₀, β, x)) 0 := by
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let V := selectedContinuationAmbientHamiltonian i normalize family
  have hJa : ContDiffOn ℝ ∞ J (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU hi hN
  have hVa : ContDiffOn ℝ ∞ V (univ ×ˢ U) :=
    contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω hi hN
  obtain ⟨hP,hQ⟩ := contDiffOn_coefficients q clock hq hClockSmooth hJa hVa
  have hCl : β ∈ closure (range C.background) :=
    isClosed_closure.mem_of_tendsto hβ
      (Eventually.of_forall fun s ↦ subset_closure (mem_range_self (s,t)))
  have hD := C.background_mem hCl
  let G (p : HilbertParameters × Jet × E) := (C.principal p, C.zeroth p)
  let H (p : HilbertParameters × Jet × E) := (NativeSelectedContinuationSection.principal q clock J p, NativeSelectedContinuationSection.zeroth q clock J V p)
  have hG := (C.principal_smooth.prodMk C.zeroth_smooth).continuousOn
  have hH := (hP.prodMk hQ).continuousOn
  have hov := isOpen_domain q hq hU
  have hBall : ∀ᶠ x : E in 𝓝 (0 : E), x ∈ ball (0 : E) S.radius :=
    isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)
  have hIn : Tendsto (fun x : E ↦ (β,x)) (𝓝 0) (𝓝 (β, (0 : E))) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hne : ∀ᶠ x : E in 𝓝 (0 : E), x ∈ ball (0 : E) S.radius ∧ (β,x) ∈ NativeSelectedContinuationSection.domain q U :=
    hBall.and (hIn.eventually (hov.mem_nhds hOK))
  have hPair : ∀ᶠ x : E in 𝓝 (0 : E), G (a₀, β, x) = H (a₀, β, x) := by
    filter_upwards [hne] with x hx
    have hβx : Tendsto (fun s ↦ (a₀, C.background (s,t), x)) l (𝓝 (a₀, β, x)) :=
      tendsto_const_nhds.prodMk_nhds (hβ.prodMk_nhds tendsto_const_nhds)
    have hLd : Tendsto (fun s ↦ G (a₀, C.background (s,t), x)) l (𝓝 (G (a₀,β,x))) :=
      (hG _ ⟨mem_univ _, hD, hx.1⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hβx, Eventually.of_forall fun s ↦
          ⟨mem_univ _, C.background_mem (subset_closure (mem_range_self (s,t))), hx.1⟩⟩)
    have htH : (a₀, β, x) ∈ (univ : Set HilbertParameters) ×ˢ NativeSelectedContinuationSection.domain q U := ⟨mem_univ _, hx.2⟩
    have hoD : IsOpen ((univ : Set HilbertParameters) ×ˢ NativeSelectedContinuationSection.domain q U) :=
      isOpen_univ.prod hov
    have hTail := hβx.eventually (hoD.mem_nhds htH)
    have hRd : Tendsto (fun s ↦ H (a₀, C.background (s,t), x)) l (𝓝 (H (a₀,β,x))) :=
      (hH _ htH).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hβx, hTail⟩)
    have hEq : (fun s ↦ G (a₀, C.background (s,t), x)) =ᶠ[l]
        (fun s ↦ H (a₀, C.background (s,t), x)) := by
      filter_upwards [hTail] with s hd
      have hz : (s,t) ∈ openStrip := ht
      have hz' : (s,t) ∈ closedStrip := Ioo_subset_Icc_self hz
      have hI : Injective (vertical q (χ (s,t),x)) := by
        have hI' := hd.2.1
        rw [hbg (s,t) hz'] at hI'
        exact hI'
      obtain ⟨hp,hq'⟩ := coefficients_match_native q clock S i normalize hU hi hN hiU hleft
        family χ hχ hq hclock hRead a₀ hz hx.1 hI
      refine Prod.ext ((C.principal_native a₀ (s,t) hz x hx.1).trans ?_)
        ((C.zeroth_native a₀ (s,t) hz x hx.1).trans ?_)
      · rw [hbg (s,t) hz']
        exact hp.symm
      · rw [hbg (s,t) hz']
        exact hq'.symm
    exact tendsto_nhds_unique hLd (hRd.congr' hEq.symm)
  have hZ : (fun x : E ↦ (G (a₀,β,x)).2) =ᶠ[𝓝 0] (fun x ↦ (H (a₀,β,x)).2) :=
    hPair.mono fun _ h ↦ congrArg Prod.snd h
  exact ⟨congrArg Prod.fst hPair.self_of_nhds, hZ.fderiv_eq⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
