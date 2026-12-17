module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldNativePotentialClosed
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeCoefficientPairRate

/-! Both actual original held coefficients are the same joint native
readout of the literal compact feature and its within first derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {E A X Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal actual held coefficient pair on the full closed strip,
preserving the exact physical displacement derivative. -/
theorem ContinuationSectionCoefficients.statePair_eq_selectedHeldNativeReadout_closed
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hω : form.IsNondegenerate)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point) (hCl : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hClock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength 1 z.1,z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z,x))) :
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let V := selectedContinuationAmbientHamiltonian i normalize family
    EqOn (fun z ↦ (C.statePrincipal z,C.statePotential z))
      (fun z ↦ nativeContinuationJetCoefficientPair q clock J V
        (a₀,(χ z,fderivWithin ℝ χ closedStrip z),(0 : E))) closedStrip := by
  dsimp only
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let V := selectedContinuationAmbientHamiltonian i normalize family
  let P := NativeSelectedContinuationSection.principal q clock J
  let Zfn := NativeSelectedContinuationSection.zeroth q clock J V
  let B := HilbertParameters × ((X × (Point →L[ℝ] X)) × E)
  let D : Set B := univ ×ˢ NativeSelectedContinuationSection.domain q U
  let p (z : Point) : B := (a₀,(χ z,fderivWithin ℝ χ closedStrip z),(0 : E))
  let j : E →L[ℝ] B := (ContinuousLinearMap.inr ℝ HilbertParameters _).comp
    (ContinuousLinearMap.inr ℝ (X × (Point →L[ℝ] X)) E)
  have hD : IsOpen D := isOpen_univ.prod (isOpen_domain q hq hU)
  have hJa := contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU i.contMDiff hN
  have hVa := contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω i.contMDiff hN
  have hPZ := contDiffOn_coefficients q clock hq hCl hJa hVa
  have hUniq : UniqueDiffOn ℝ closedStrip := by
    have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
    rw [he]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  have hp : ContinuousOn p closedStrip :=
    continuousOn_const.prodMk ((hχ.continuousOn.prodMk
      (hχ.continuousOn_fderivWithin hUniq (by simp))).prodMk continuousOn_const)
  have hpD : MapsTo p closedStrip D := by
    intro z hz
    let h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    refine ⟨mem_univ _,originalTube_verticalReadout_injective S i q hq χ hRead hz h₀,?_⟩
    change q (χ z,(0 : E)) ∈ U
    rw [hRead z hz 0 h₀]
    exact hiU (mem_univ _)
  have hOpen : EqOn C.statePrincipal (P ∘ p) openStrip := by
    intro z hz
    let h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    have hI : Injective (vertical q (χ z,0)) := (hpD (Ioo_subset_Icc_self hz)).2.1
    have e := (coefficients_match_native q clock S i normalize hU i.contMDiff hN hiU hleft
      family χ hχ hq hClock hRead a₀ hz h₀ hI).1
    exact (C.principal_native a₀ z hz 0 h₀).trans e.symm
  have hd : closedStrip ⊆ closure openStrip := by
    have h₀ : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have h₁ : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [h₀,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one,h₁]
  have hPrincipal := hOpen.of_subset_closure C.statePrincipal_smooth.continuousOn
    (hPZ.1.continuousOn.comp hp hpD) (fun _ h ↦ Ioo_subset_Icc_self h) hd
  have hPotential := C.statePotential_eq_selectedHeldNativeReadout_closed hω i normalize
    hU hN hiU hleft q hq clock hCl χ hχ hClock hRead
  intro z hz
  apply Prod.ext
  · exact hPrincipal hz
  · change C.statePotential z = (fderiv ℝ Zfn (p z)).comp j
    have hQ : HasFDerivAt (fun x : E ↦ (a₀,(χ z,fderivWithin ℝ χ closedStrip z),x)) j 0 :=
      (hasFDerivAt_prodMk_right a₀ ((χ z, fderivWithin ℝ χ closedStrip z),(0 : E))).comp 0
        (hasFDerivAt_prodMk_right (χ z, fderivWithin ℝ χ closedStrip z) (0 : E))
    have hDf : DifferentiableAt ℝ Zfn (p z) :=
      (hPZ.2.differentiableOn (by simp) (p z) (hpD hz)).differentiableAt (hD.mem_nhds (hpD hz))
    let lift (x : E) : B := (a₀,(χ z,fderivWithin ℝ χ closedStrip z),x)
    let zf : E → E := Zfn ∘ lift
    have hLift : HasFDerivAt lift j (0 : E) := hQ
    have hZ : HasFDerivAt Zfn (fderiv ℝ Zfn (p z)) (lift 0) := hDf.hasFDerivAt
    have hVar : HasFDerivAt zf ((fderiv ℝ Zfn (p z)).comp j) (0 : E) :=
      HasFDerivAt.comp (f := lift) (g := Zfn) (g' := fderiv ℝ Zfn (p z)) (0 : E) hZ hLift
    have hNative := hPotential hz
    change C.statePotential z = fderiv ℝ zf 0 at hNative
    exact hNative.trans hVar.fderiv

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.statePair_eq_selectedHeldNativeReadout_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.statePair_eq_selectedHeldNativeReadout_closed

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
