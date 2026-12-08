module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionSphere
public import JainFirst.Unconditional.ContinuationBubbles.CompactActualFinitePlaneReadback
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases
import JainFirst.StripBubbleEnergy
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualSmall
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches

/-! Storage of the genuine normalized compact interior smaller chart:
keep the exact full-plane graph jets until the original-energy compact
tests are proved, then record the same sphere in the terminal packing. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "ι" => sphereProductInclusion (Dart E)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- At a retained interior root, genuine Hofer bounds on the original
selected graph produce one terminal sphere with its original native
affine footprint on each fixed compact set, even after arbitrary
prior strict refinements of the physical strips. -/
theorem compact_trimmed_interior_actual_chart_of_normalized
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hData : CompactBubbleLocalDatum u σ a D' p)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
        complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
          complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (u (σ n)).energy ≤ A) :
    ∃ (τ : ℕ → ℕ) (C : NativeTrimmedPayloadChart u (σ ∘ τ) D' p L₀ L₁ univ),
      StrictMono τ ∧ C.center = (fun n ↦ (a (τ n) : ℂ) + c (τ n)) ∧ C.scale = ε ∘ τ ∧
      C.domain = univ ∧ C.exceptional = ∅ ∧
      NativeAffineSourceFence C.center C.scale C.domain ∧ C.terminal.payload.area ≤ A ∧
      NativePhysicalAffineMapReadback u (σ ∘ τ) C.center C.scale C.map C.domain C.exceptional := by
  let G := Diffeomorph.refl IG (R2 × X) ∞
  have hG : (G.symm : R2 × X → R2 × X) = id := rfl
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hΩ.2 D')
  let w := selectedWindowGaugedComplexGraph G u σ a
  let e := Prod.map (id : R2 → R2) ι
  let z₀ := LInv p
  obtain ⟨N,hN⟩ := eventually_atTop.1 hData
  let ν := fun n : ℕ ↦ n + N
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hData' (n : ℕ) := hN (ν n) (Nat.le_add_left _ _)
  let Agraph := G.symm '' ((L '' closedBall z₀ 1) ×ˢ (univ : Set X))
  have hAgraph : IsCompact Agraph :=
    (((isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous).prod isCompact_univ).image G.symm.continuous
  have hw (n : ℕ) : ContMDiffOn IC IG ∞ (w (ν n)) (complexStrip ∩ ball z₀ 1) :=
    (selectedWindowGaugedComplexGraph_smooth G u σ a (ν n)).mono inter_subset_left
  have hK (n : ℕ) : MapsTo (w (ν n)) (complexStrip ∩ ball z₀ 1) Agraph := by
    intro z hz
    exact ⟨(L z,selectedBubbleWindowMap u σ a (ν n) (L z)),
      ⟨⟨z,ball_subset_closedBall hz.2,rfl⟩,mem_univ _⟩,rfl⟩
  have hCR (n : ℕ) (z : ℂ) (hz : z ∈ OpenC ∩ ball z₀ 1) :
      mfderiv IC IG (w (ν n)) z Complex.I = J (w (ν n) z) (mfderiv IC IG (w (ν n)) z (1 : ℂ)) := by
    have hz' : L z ∈ openStrip := hz.1
    have hDiff := (((compact_bubble_window_smooth u σ a (ν n)).mono
      (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz')).mdifferentiableAt (by simp)
    exact local_gauged_complex_graph_equation G hΩ.2 hDiff ((hData' n z hz).1)
  have hScale' : ∀ᶠ n in atTop,
      ε (ν n) * ‖fderivWithin ℝ (e ∘ w (ν n)) complexStrip (c (ν n))‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c (ν n)) y ≤ ε (ν n) * R (ν n) →
        ε (ν n) * ‖fderivWithin ℝ (e ∘ w (ν n)) complexStrip y‖ ≤ 2 := by
    simpa only [e,w,hG,selectedWindowGaugedComplexGraph,compactSelectedPhysicalGraph,
      Function.id_comp,Function.comp_assoc] using
      hν.tendsto_atTop.eventually hScale
  obtain ⟨κ,Γ,hκ,hΓ,hΓCR,hNorm,hΓK,hVal,hTan,hJets⟩ :=
    exists_smooth_plane_graph_limit_of_normalized
      (compact_bubble_graph_embedding (E := E)).isEmbedding
      (compact_bubble_graph_embedding (E := E)).isImmersion J hw hCR hAgraph hK
      (hc.comp hν.tendsto_atTop) (hb.comp hν.tendsto_atTop) (ht.comp hν.tendsto_atTop)
      (fun n ↦ hε (ν n)) (hε₀.comp hν.tendsto_atTop) (hR.comp hν.tendsto_atTop)
      (hShrink.comp hν.tendsto_atTop) hScale'
  let τ := ν ∘ κ
  have hτ : StrictMono τ := hν.comp hκ
  have hT := hτ.tendsto_atTop
  have hΓNC : ∃ x y, Γ x ≠ Γ y := by
    by_contra! h
    have hConst : e ∘ Γ = fun _ ↦ e (Γ 0) := funext fun x ↦ congrArg e (h x 0)
    rw [hConst,fderiv_const_apply,norm_zero] at hNorm
    exact zero_ne_one hNorm
  let eM := compact_bubble_native_embedding (E := E)
  let f := selectedShiftedBubbleDensity u σ a
  have hBudget : ∀ᶠ n in atTop, (∫ z in (univ : Set ℂ), f (τ n) z) ≤ A :=
    (hT.eventually hA).mono fun n hn ↦ ((selected_shifted_bubble_density_control u σ a (τ n)).2.2 univ).trans hn
  obtain ⟨S,hNC,hPos,hBound,hRead,hMark,_⟩ :=
    exists_native_interior_sphere_of_local_gauged_plane_limit (D := D') hΩ G
      eM.isEmbedding eM.isImmersion.contMDiff
      (selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ))
      (fun n ↦ compact_bubble_window_smooth u (σ ∘ τ) (a ∘ τ) n)
      isCompact_univ (hc.comp hT) (fun n ↦ hε (τ n))
      (hε₀.comp hT) (hb.comp hT) (ht.comp hT)
      ((hT.eventually hData).mono fun _ hn z hz ↦ (hn z hz).1)
      hΓ (fun _ ↦ mem_univ _) hΓNC hΓCR hTan (f ∘ τ)
      (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).1)
      (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).2.1)
      ((hT.eventually hData).mono fun _ hn z hz ↦ (hn z hz).2)
      MeasurableSet.univ univ_mem hBudget
  have hP : L z₀ = p := Complex.equivRealProdCLM.apply_symm_apply p
  let S' : HolomorphicSphere (D'.complexStructure.freezeSmooth p) := hP ▸ S
  have hS : S'.val = S.val := by dsimp [S']
  have hRead' : (fun z : ℂ ↦ S'.val (z : OnePoint ℂ)) = fun z ↦ (G (Γ z)).2 :=
    funext fun z ↦ by rw [hS,hRead]
  have hTests := native_plane_rescaling_compact_footprints G hΩ.2 D' u (σ ∘ τ) (a ∘ τ)
    (hc.comp hT) (fun n ↦ hε (τ n)) (hε₀.comp hT) (hb.comp hT) (ht.comp hT)
    (hT.eventually hData) hΓ hΓCR (compact_bubble_graph_embedding (E := E)).isEmbedding
    hVal (fun q ↦ hJets q 1)
  rw [← hRead'] at hTests
  have hPos' : 0 < S'.area Ω := by simpa only [HolomorphicSphere.area,hS] using hPos
  have hBound' : S'.area Ω ≤ A := by simpa only [HolomorphicSphere.area,hS] using hBound
  have hMark' : Tendsto (fun z : ℂ ↦ S'.val (z : OnePoint ℂ)) (cocompact ℂ)
      (𝓝 (S'.val OnePoint.infty)) := by rw [hRead',hS]; exact hMark
  let payload : NativeFrozenBubblePayload D' p L₀ L₁ :=
    .sphere S' (by simpa only [hS] using hNC) hPos'
  let C : NativeTrimmedPayloadChart u (σ ∘ τ) D' p L₀ L₁ univ :=
    ⟨(fun n ↦ (a (τ n) : ℂ) + c (τ n)),ε ∘ τ,univ,∅,(fun z ↦ S'.val (z : OnePoint ℂ)),
      .inl rfl,Eventually.of_forall (fun n ↦ (hε (τ n)).ne'),
      (integrable_sphere_areaDensity (form := Ω) S').integrableOn,
      { payload := payload
        confined := fun _ ↦ mem_univ _
        domain := rfl
        readback := fun _ _ ↦ rfl
        area := by simp only [payload,NativeFrozenBubblePayload.area,HolomorphicSphere.area,setIntegral_univ]
        mark := hMark' },NativeTrimmedFootprintReadback.of_full hTests⟩
  have hGraph (n : ℕ) : w (ν (κ n)) =
      compactSelectedPhysicalGraph u (σ ∘ τ) (a ∘ τ) n := rfl
  have hRead'' : EqOn (Prod.snd ∘ Γ) (fun z : ℂ ↦ S'.val (z : OnePoint ℂ))
      ((∅ : Finset ℂ) : Set ℂ)ᶜ := by
    intro z _
    exact (congrFun hRead' z).symm
  have hActual := compact_actual_finite_plane_of_graph_jets u (σ ∘ τ) (a ∘ τ)
    (c ∘ τ) (ε ∘ τ) ∅ (e := e) (compact_bubble_graph_embedding (E := E)).isEmbedding
    (Γ := Γ) (v := fun z ↦ S'.val (z : OnePoint ℂ)) C.tests hRead'' hΓ.contMDiffOn
    (by
      simpa only [e,hGraph,τ,Function.comp_apply,Finset.coe_empty,compl_empty] using
        hVal.tendstoLocallyUniformlyOn (s := (univ : Set ℂ)))
    (by
      intro q k
      simpa only [hGraph,τ,Function.comp_apply,Finset.coe_empty,compl_empty,univ_inter]
        using hJets q k)
  exact ⟨τ,C,hτ,rfl,rfl,rfl,rfl,(fun _ _ _ ↦ mem_univ _),hBound',hActual⟩


/-- At a retained interior root, genuine Hofer bounds on the original
selected graph produce one terminal sphere with its original native
affine footprint on each fixed compact set, even after arbitrary
prior strict refinements of the physical strips. -/
theorem compact_trimmed_interior_chart_of_normalized
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (_hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ a D' p)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
        complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u σ a n)
          complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (u (σ n)).energy ≤ A) :
    ∃ (τ : ℕ → ℕ) (C : NativeTrimmedPayloadChart u (σ ∘ τ) D' p L₀ L₁ univ),
      StrictMono τ ∧ C.center = (fun n ↦ (a (τ n) : ℂ) + c (τ n)) ∧ C.scale = ε ∘ τ ∧
      C.domain = univ ∧ C.exceptional = ∅ ∧
      NativeAffineSourceFence C.center C.scale C.domain ∧ C.terminal.payload.area ≤ A := by
  obtain ⟨τ,C,hτ,hC,hD,hS,hZ,hFence,hBound,_⟩ := compact_trimmed_interior_actual_chart_of_normalized
    u σ a D' hData hc hε hε₀ hb ht hR hShrink hScale hA
  exact ⟨τ,C,hτ,hC,hD,hS,hZ,hFence,hBound⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_trimmed_interior_chart_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_trimmed_interior_chart_of_normalized

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_trimmed_interior_actual_chart_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_trimmed_interior_actual_chart_of_normalized
