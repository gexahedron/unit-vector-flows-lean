module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionTerminal
public import JainFirst.StripBubbleEnergy
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryLocalReadoutFixed
public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalNativeFinish

/-! A stronger companion to compact root extraction, keeping the actual
input graph, plane clearance, and signed boundary gap on its own chosen
native sphere or disc. It does not modify the paper extraction theorem. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}


/-- Physical graph branch of the actual plane normalization. Its true
sphere and original finite area are kept with the exact tangent equation. -/
def CompactPhysicalPlaneRoot (D' : ContinuationData Ω) (p : R2) (A : ℝ)
    (g : ℕ → ℂ → R2 × X) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  let e : R2 × X → R2 × Y := Prod.map id ι
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  ∃ Γ : ℂ → R2 × X, ContMDiff IC IG ∞ Γ ∧
    (∀ z, mfderiv IC IG Γ z Complex.I = J (Γ z) (mfderiv IC IG Γ z (1 : ℂ))) ∧
    (∀ z, (Γ z).1 = L (LInv p)) ∧
    IntegrableOn (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ) univ ∧
    CompactPhysicalSphereAt D' p A Γ ∧
    TendstoLocallyUniformly (fun n ↦ e ∘ g n ∘ StableExtraction.planeRescale (c n) (ε n))
      (e ∘ Γ) atTop ∧
    ∀ x k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG x ∘ g n ∘ StableExtraction.planeRescale (c n) (ε n)))
      (iteratedFDeriv ℝ k (extChartAt IG x ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG x).source)

/-- The physical half-plane graph uses the literal selected stable edge
coordinate. The same graph carries the actual fixed-brane disc. -/
def CompactPhysicalBoundaryRoot (D' : ContinuationData Ω) (B : Set X) (p : R2) (A : ℝ)
    (top : Bool) (_ : ℝ) (g : ℕ → ℂ → R2 × X) (c : ℕ → ℝ) (ε : ℕ → ℝ) : Prop :=
  let e : R2 × X → R2 × Y := Prod.map id ι
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  ∃ Γ : ℂ → R2 × X, ContMDiffOn IC IG ∞ Γ HP ∧
    (∀ z ∈ HP, mfderivWithin IC IG Γ HP z Complex.I =
      J (Γ z) (mfderivWithin IC IG Γ HP z (1 : ℂ))) ∧
    (∀ z ∈ HP, (Γ z).1 = L (LInv p)) ∧
    IntegrableOn (boundaryAreaDensity Ω (Prod.snd ∘ Γ) HP) HP ∧
    CompactPhysicalDiscAt D' B p A Γ ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ g n ∘ boundaryAffine top (c n) (ε n))
      (e ∘ Γ) atTop HP ∧
    ∀ x k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IG x ∘ g n ∘ boundaryAffine top (c n) (ε n)) HP)
      (iteratedFDerivWithin ℝ k (extChartAt IG x ∘ Γ) HP) atTop (HP ∩ Γ ⁻¹' (extChartAt IG x).source)

/-- This strong form keeps the required source clearance on the same
single graph witness as its native sphere or disc and every chart jet. -/
def CompactPhysicalPackingRoot (D' : ContinuationData Ω) (L₀ L₁ : Set X)
    (g : ℕ → ℂ → R2 × X) (p : R2) (A : ℝ) : Prop :=
  ∃ (c : ℕ → ℂ) (ε : ℕ → ℝ),
    (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
    ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
      CompactPhysicalPlaneRoot D' p A g c ε) ∨
    ∃ top : Bool, p.2 = (if top then 1 else 0) ∧
      ∃ r ≥ 0, Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 r) ∧
        CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p A top r g (Complex.re ∘ c) ε)

/-- Native sphere or disc at a genuine retained point. The area is paid
by the original translated energy on any one supplied physical
neighbourhood, so this also applies to disjoint accounting footprints. -/
theorem exists_compact_physical_packing_root
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v : R2 → X}
    (h : NativeSelectedBubbleWindows u σ a δ univ Z v) {p : R2} (hp : p ∈ Z)
    (D' : ContinuationData Ω) (hData : CompactBubbleLocalDatum u σ a D' p)
    {U : Set ℂ} (hMeas : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv p))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ CompactPhysicalPackingRoot D' L₀ L₁
      (compactSelectedPhysicalGraph u σ a ∘ τ) p A := by
  obtain ⟨τ,c,ε,hτ,hε,hc,hε₀,hCase⟩ := compact_selected_graph_cases F b u hL hU h hp D' hData
  refine ⟨τ,hτ,c,ε,hε,hc,hε₀,?_⟩
  let g := compactSelectedPhysicalGraph u σ a
  let e : R2 × X → R2 × Y := Prod.map id ι
  let z₀ := LInv p
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let K := (L '' closedBall z₀ 1) ×ˢ (univ : Set X)
  let w (n : ℕ) := selectedBubbleWindowMap u σ a (τ n)
  let d (n : ℕ) := selectedShiftedBubbleDensity u σ a (τ n)
  have hw (n : ℕ) := compact_bubble_window_smooth u σ a (τ n)
  have hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D' (w n) (L z) :=
    (hτ.tendsto_atTop.eventually hData).mono fun _ h z hz ↦ (h z hz).1
  have hD : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, d n z = localContinuationDensity D' (w n) (L z) :=
    (hτ.tendsto_atTop.eventually hData).mono fun _ h z hz ↦ (h z hz).2
  have hBd : ∀ᶠ n in atTop, (∫ z in U, d n z) ≤ A := hτ.tendsto_atTop.eventually hA
  have hInt (n : ℕ) : Integrable (d n) := (selected_shifted_bubble_density_control u σ a (τ n)).1
  have hNonneg (n : ℕ) (z : ℂ) : 0 ≤ d n z :=
    (selected_shifted_bubble_density_control u σ a (τ n)).2.1 z
  have hEmbed : IsEmbedding e := (compact_bubble_graph_embedding (E := E)).isEmbedding
  have hDisc
      (top : Bool)
      (hB : CompactRemovalBraneAt (if top then L₁ else L₀))
      {r : ℝ} (hr : 0 ≤ r)
      (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 r))
      (hΓ : HalfPlaneGraphRescalingLimit e J K
        ({q : R2 | q.2 = (if top then 1 else 0)} ×ˢ (if top then L₁ else L₀)) top r (g ∘ τ) c ε) :
      CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p A top r (g ∘ τ) (Complex.re ∘ c) ε := by
    obtain ⟨B,hM,hBL,hC,hLag,hRange⟩ := hB
    let _ := hM
    let _ := hBL
    let _ := hC
    have hClosed : IsClosed (range B.embedding) :=
      (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
    obtain ⟨Γ,hΓs,hΓeq,hΓtrace,hNorm,_,hVal,hJets⟩ := hΓ
    let G := Diffeomorph.refl IG (R2 × X) ∞
    have hCR' : ∀ z ∈ HP, mfderivWithin IC IG Γ HP z Complex.I =
        SmoothAlmostComplexStructure.pullback G J (Γ z)
          (mfderivWithin IC IG Γ HP z (1 : ℂ)) := by
      simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hΓeq
    obtain ⟨hp',hBase,hGconf,hNC,hArea,hBound⟩ :=
      native_boundary_local_graph_readout (D := D') (hΩ).isNondegenerate G
        hEmbed w hw top (isCompact_univ : IsCompact (univ : Set X)) (fun _ ↦ mapsTo_univ _ _)
        hc hε hε₀ hr hGap hEq hΓs hCR' hNorm
        hVal (fun x ↦ hJets x 1)
        d hInt hNonneg hD hMeas hNear hBd
    have hTrace' (z : ℂ) (hz : z.im = 0) :
        Γ z ∈ range (Prod.map (graphBoundaryLine (L z₀).2) B.embedding) := by
      rw [graphProductLabel_range]
      have ht := hΓtrace z hz
      refine ⟨congrArg Prod.snd (hBase z hz.ge),?_⟩
      change (Γ z).2 ∈ B.support
      rw [hRange]
      exact ht.2
    obtain ⟨disc,hd,hPos,hRead,hMass,hMark,_⟩ :=
      fixed_boundary_disc_of_physical_graph (hΩ).isNondegenerate (hΩ).isClosed D'
        compact_bubble_native_embedding hLag hClosed hRange.symm isCompact_univ
        hΓs hBase hΓeq hTrace' hGconf hArea hNC
    refine ⟨Γ,hΓs,hΓeq,hBase,hArea,?_,hVal,hJets⟩
    exact ⟨disc,hd,hPos,hMass.trans_le hBound,hRead,hMass,hMark,
      boundary_bubble_tendsto_infinity_mark disc.val hRead⟩
  rcases hCase with ⟨hl,hr,Γ,hΓ,hCR,hNorm,_,hVal,hTan,hJets⟩ |
    ⟨hEdge,r,hr,hGap,hΓ⟩ | ⟨hEdge,r,hr,hGap,hΓ⟩
  · let G := Diffeomorph.refl IG (R2 × X) ∞
    have hNC : ∃ x y, Γ x ≠ Γ y := by
      by_contra! h'
      have hConst : e ∘ Γ = fun _ ↦ e (Γ 0) := funext fun x ↦ congrArg e (h' x 0)
      rw [hConst,fderiv_const_apply,norm_zero] at hNorm
      exact zero_ne_one hNorm
    have hCR' : ∀ z, mfderiv IC IG Γ z Complex.I =
        SmoothAlmostComplexStructure.pullback G J (Γ z) (mfderiv IC IG Γ z (1 : ℂ)) := by
      simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hCR
    obtain ⟨s,hNC',hPos,hBound,hRead,hInf,_⟩ :=
      exists_native_interior_sphere_of_local_gauged_plane_limit (D := D') hΩ G
        compact_bubble_native_embedding.isEmbedding compact_bubble_native_embedding.isImmersion.contMDiff
        w hw isCompact_univ hc hε hε₀ hl hr hEq hΓ (fun _ ↦ mem_univ _) hNC hCR'
        (fun z a' ↦ hTan z a')
        d hInt hNonneg hD hMeas hNear hBd
    have hBase (z : ℂ) : (Γ z).1 = L z₀ := by
      have hVal' := (tendstoLocallyUniformlyOn_univ.2 hVal).tendsto_at (mem_univ z)
      have hV := hEmbed.isInducing.tendsto_nhds_iff.2 hVal'
      have h₁ := (continuous_fst.tendsto (Γ z)).comp hV
      have h₂ := (Complex.equivRealProdCLM.continuous.tendsto z₀).comp (tendsto_planeAffine c ε hc hε₀ z)
      exact tendsto_nhds_unique h₁ h₂
    have hArea : IntegrableOn (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ) univ := by
      have hh : (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) = Prod.snd ∘ Γ := funext hRead
      have hi := StripCompactness.integrable_sphere_areaDensity (form := Ω) s
      rw [hh] at hi
      exact hi.integrableOn
    exact Or.inl ⟨hl,hr,Γ,hΓ,hCR,hBase,hArea,⟨s,hNC',hPos,hBound,hRead,hInf⟩,hVal,hJets⟩
  · exact Or.inr ⟨false,hEdge,r,hr,hGap,hDisc false hL hr hGap hΓ⟩
  · exact Or.inr ⟨true,hEdge,r,hr,hGap,hDisc true hU hr hGap hΓ⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_physical_packing_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_physical_packing_root
