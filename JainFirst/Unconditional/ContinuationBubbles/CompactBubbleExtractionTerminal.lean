module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryLocalReadoutFixed
public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalNativeFinish

/-! Genuine frozen finite-area bubbles on the actual compact physical graph.
No independently chosen sphere, disc, shifted maps or energy budget. -/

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

/-- The exact frozen physical sphere and its original graph trace at every
rescaled point, including its true value at the node at infinity. -/
def CompactPhysicalSphereAt (D' : ContinuationData Ω) (p : R2) (A : ℝ)
    (Γ : ℂ → R2 × X) : Prop :=
  ∃ s : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (LInv p))),
    (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area Ω ∧ s.area Ω ≤ A ∧
    (∀ z : ℂ, s.val (z : OnePoint ℂ) = (Γ z).2) ∧
    Tendsto (Prod.snd ∘ Γ) (cocompact ℂ) (𝓝 (s.val OnePoint.infty))

/-- The exact fixed-boundary disc with its Cayley original-map readback,
retained physical area, and actual boundary value at the node at infinity. -/
def CompactPhysicalDiscAt (D' : ContinuationData Ω) (B : Set X) (p : R2) (A : ℝ)
    (Γ : ℂ → R2 × X) : Prop :=
  ∃ d : HolomorphicDisc I B (D'.complexStructure.freezeSmooth (L (LInv p))),
    d.val.Nonconstant ∧ 0 < d.val.area Ω ∧ d.val.area Ω ≤ A ∧
    (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = (Γ z).2) ∧
    d.val.area Ω = ∫ z in HP, boundaryAreaDensity Ω (Prod.snd ∘ Γ) HP z ∧
    d.val 1 ∈ B ∧
    Tendsto (Prod.snd ∘ Γ) (Bornology.cobounded ℂ ⊓ 𝓟 HP) (𝓝 (d.val 1))

/-- One actual positive physical bubble, with original graph jets and the
one strict refinement that owns its centres and scales. -/
def CompactNativeBubbleAt (D' : ContinuationData Ω) (L₀ L₁ : Set X)
    (g : ℕ → ℂ → R2 × X) (p : R2) (A : ℝ) : Prop :=
  let e : R2 × X → R2 × Y := Prod.map id ι
  ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℕ → ℝ),
    StrictMono τ ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
    ((∃ Γ : ℂ → R2 × X, ContMDiff IC IG ∞ Γ ∧ CompactPhysicalSphereAt D' p A Γ ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ g (τ n) ∘
          StableExtraction.planeRescale (c n) (ε n)) (e ∘ Γ) atTop ∧
        ∀ x k, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG x ∘ g (τ n) ∘ StableExtraction.planeRescale (c n) (ε n)))
          (iteratedFDeriv ℝ k (extChartAt IG x ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG x).source)) ∨
      ∃ upper : Bool, p.2 = (if upper then 1 else 0) ∧
        ∃ Γ : ℂ → R2 × X, ContMDiffOn IC IG ∞ Γ HP ∧
          CompactPhysicalDiscAt D' (if upper then L₁ else L₀) p A Γ ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ g (τ n) ∘ boundaryAffine upper (c n).re (ε n)) (e ∘ Γ) atTop HP ∧
          ∀ x k, TendstoLocallyUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IG x ∘ g (τ n) ∘
              boundaryAffine upper (c n).re (ε n)) HP)
            (iteratedFDerivWithin ℝ k (extChartAt IG x ∘ Γ) HP) atTop
            (HP ∩ Γ ⁻¹' (extChartAt IG x).source))

/-- Native sphere or disc at a genuine retained point. The area is paid
by the original translated energy on any one supplied physical
neighbourhood, so this also applies to disjoint accounting footprints. -/
theorem compact_native_bubble_at
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v : R2 → X}
    (h : NativeSelectedBubbleWindows u σ a δ univ Z v) {p : R2} (hp : p ∈ Z)
    (D' : ContinuationData Ω) (hData : CompactBubbleLocalDatum u σ a D' p)
    {U : Set ℂ} (hMeas : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv p))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A) :
    CompactNativeBubbleAt D' L₀ L₁ (compactSelectedPhysicalGraph u σ a) p A := by
  obtain ⟨τ,c,ε,hτ,hε,hc,hε₀,hCase⟩ := compact_selected_graph_cases F b u hL hU h hp D' hData
  refine ⟨τ,c,ε,hτ,hε,hc,hε₀,?_⟩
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
      ∃ Γ : ℂ → R2 × X, ContMDiffOn IC IG ∞ Γ HP ∧
          CompactPhysicalDiscAt D' (if top then L₁ else L₀) p A Γ ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ g (τ n) ∘ boundaryAffine top (c n).re (ε n)) (e ∘ Γ) atTop HP ∧
          ∀ x k, TendstoLocallyUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IG x ∘ g (τ n) ∘
              boundaryAffine top (c n).re (ε n)) HP)
            (iteratedFDerivWithin ℝ k (extChartAt IG x ∘ Γ) HP) atTop
            (HP ∩ Γ ⁻¹' (extChartAt IG x).source) := by
    obtain ⟨B,hM,hBL,hC,hLag,hRange⟩ := hB
    let _ := hM
    let _ := hBL
    let _ := hC
    have hClosed : IsClosed (range B.embedding) :=
      (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
    obtain ⟨Γ,hΓs,hΓeq,_,hNorm,_,hVal,hJets⟩ := hΓ
    have hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball z₀ 1,
        z.im = (if top then 1 else 0) → w n (L z) ∈ (if top then L₁ else L₀) :=
      Eventually.of_forall fun n z _ hz ↦ compact_bubble_window_trace u σ a (τ n) z top hz
    obtain ⟨disc,hd,hPos,hArea,hRead,hMass,hMark,hInf,_⟩ :=
      exists_native_fixed_boundary_disc_of_local_physical_limit (D := D') hΩ compact_bubble_native_embedding
        hLag hClosed top hRange.symm w hw isCompact_univ (fun _ ↦ mapsTo_univ _ _)
        hc hε hε₀ hr hGap hEq hTrace hΓs hΓeq hEmbed hNorm hVal (fun z ↦ hJets z 1)
        d hInt hNonneg hD hMeas hNear hBd
    exact ⟨Γ,hΓs,⟨disc,hd,hPos,hArea,hRead,hMass,hMark,hInf⟩,hVal,hJets⟩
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
    exact Or.inl ⟨Γ,hΓ,⟨s,hNC',hPos,hBound,hRead,hInf⟩,hVal,hJets⟩
  · exact Or.inr ⟨false,hEdge,hDisc false hL hr hGap hΓ⟩
  · exact Or.inr ⟨true,hEdge,hDisc true hU hr hGap hΓ⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_native_bubble_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_native_bubble_at
