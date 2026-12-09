module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideLens
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedIntermediary
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.StripCompactnessRescaling

/-! Common original endpoint rays on every occupied signed wide band
of a compact mixed root. Each limit comes from the actual finite
intrusion set and original density. Only compact finite sample
completion is used to get full positive rays. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem exists_compact_boundary_root_mixed_wide_band_rays
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {floor : ℕ → ℝ} (hFloorPos : ∀ n, 0 < floor n)
    (hD : ∀ᶠ n in atTop, floor n = cylindricalSphereClearance top (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/floor n) atTop (𝓝 0))
    {J : Type*} [Fintype J] (width : J → ℕ → ℝ) (hw : ∀ j n,0 < width j n)
    (hw₀ : ∀ j,Tendsto (width j) atTop (𝓝 0))
    (hBelow : ∀ j, RadialBelow floor (width j))
    (hAnc : ∀ j k, NativeAffineParent P.center P.scale P.attachment inner k →
      Tendsto (fun n ↦ width j n/P.scale k n) atTop (𝓝 0)) :
    let s := a (level (Q.root inner)) ∘ R.select
    let p₀ := p (Q.root inner)
    let c (n : ℕ) := compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))
    ∃ (τ : ℕ → ℕ) (mark : J → X) (ray : J → ℝ → X), StrictMono τ ∧
      StrictMono (P.subsequence ∘ τ) ∧ ∀ j,
        mark j ∈ (if top then L₁ else L₀) ∧
        Tendsto (ray j) (𝓝[>] (0:ℝ)) (𝓝 (mark j)) ∧ Tendsto (ray j) atTop (𝓝 (mark j)) ∧
        ∀ t > 0, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
          (boundarySourceAffine top p₀ (c (τ n)+((width j (τ n)*t:ℝ):ℂ)))) atTop (𝓝 (ray j t)) := by
  classical
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c₀ (n : ℕ) := P.center inner n-(s n:ℂ)
  let c (n : ℕ) := compactSignedNeckCenter top p₀ (c₀ n)
  let m (j : J) (n : ℕ) (t : ℝ) := selectedBubbleWindowMap u P.subsequence s n
    (boundarySourceAffine top p₀ (c n+((width j n*t:ℝ):ℂ)))
  let A (j : J) (ψ : ℕ → ℕ) : Prop := ∃ (x : X) (ray : ℝ → X),
    x ∈ (if top then L₁ else L₀) ∧ Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 x) ∧
      Tendsto ray atTop (𝓝 x) ∧ ∀ t > 0,Tendsto (fun n ↦ m j (ψ n) t) atTop (𝓝 (ray t))
  have hc : Tendsto c atTop (𝓝 0) :=
    compactSignedNeckCenter_tendsto top (oldActual.shapes.anchors.anchor inner).1
  have hD₀ : ∀ᶠ n in atTop, floor n = cylindricalSphereClearance top (c₀ n) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [c₀,cylindricalSphereClearance] using hn
  have hC (j : Fin N) : ∀ᶠ n in atTop, (P.center j n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [(oldActual.shapes.shape j).eventually_local_center_in_strip (fun _ ↦ 0)
      (P.scale_nonzero j)] with n hn
    simpa [complexStrip] using hn
  have hW (j : J) : Tendsto (fun n ↦ P.scale inner n/width j n) atTop (𝓝 0) := by
    have hh := hInner.mul (hBelow j)
    rw [zero_mul] at hh
    refine hh.congr fun n ↦ ?_
    rw [div_mul_div_comm,mul_comm (floor n) (width j n),mul_div_mul_right _ _ (hFloorPos n).ne']
  have hP (n : ℕ) : (s n : ℂ)+c₀ n = P.center inner n := by dsimp [c₀]; abel
  have hPivot (j : J) : Tendsto (fun n ↦ (((s n:ℂ)+Complex.equivRealProdCLM.symm
      (boundarySourceAffine top p₀ (c n)))-P.center inner n)/(width j n:ℂ)) atTop (𝓝 0) := by
    simpa only [c,hP] using compact_boundary_root_mixed_pivot_above_clearance top p₀ hEdge s
      hFloorPos hD₀ (hBelow j)
  have hStep (j : J) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ A j (ψ ∘ ψ') := by
    let hψT := hψ.tendsto_atTop
    have hAncψ (k : Fin N) (hk : NativeAffineParent (fun k ↦ P.center k ∘ ψ) (fun k ↦ P.scale k ∘ ψ)
        P.attachment inner k) :
        Tendsto (fun n ↦ width j (ψ n)/P.scale k (ψ n)) atTop (𝓝 0) :=
      (hAnc j k (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner k) hψ hk)).comp hψT
    have hDn : Tendsto (fun n ↦
        cylindricalSphereClearance top (P.center inner (ψ n))/width j (ψ n)) atTop (𝓝 0) := by
      apply ((hBelow j).comp hψT).congr'
      filter_upwards [hψT.eventually hD] with n hn
      simp only [Function.comp_apply,hn]
    obtain ⟨κ,F,hκ,hF,hLens⟩ := exists_compact_boundary_root_mixed_wide_lens top
      (fun i ↦ P.center i ∘ ψ) (fun i ↦ P.scale i ∘ ψ) P.domain P.attachment inner
      (fun n ↦ hw j (ψ n)) hDn (fun k ↦ hψT.eventually (hC k))
      (fun k ↦ hψT.eventually (P.scale_nonzero k)) P.domain_closed
      ((hW j).comp hψT) (fun k hk ↦ (P.pair inner k hk).refine hψ) hAncψ
    let sel := ψ ∘ κ
    have hs : StrictMono sel := hψ.comp hκ
    let ht := hs.tendsto_atTop
    let Qs := Q.refineOriginal sel hs
    let Rs := R.refineOriginal sel hs
    have hAd (i : Fin N) (q : ℂ) (hq : q ∈ P.attachment i)
        (hp : Tendsto (fun n ↦ (P.center inner (sel n)-P.center i (sel n))/(P.scale i (sel n):ℂ))
          atTop (𝓝 q))
        (he : Tendsto (fun n ↦ P.scale inner (sel n)/P.scale i (sel n)) atTop (𝓝 0)) :
        Tendsto (fun n ↦ width j (sel n)/P.scale i (sel n)) atTop (𝓝 0) := by
      exact (hAnc j i (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner i) hs
        ⟨q,hq,hp,he⟩)).comp ht
    obtain ⟨ν,x,hν,_,hx,hVal⟩ := compact_boundary_root_mixed_intermediary_values
      g Qs Rs hMax (oldActual.refineOriginal hs) inner top hL hU hCut hNeg hPos hEdge
      (ht.eventually hData) (c := c ∘ sel) (d := width j ∘ sel) (hc.comp ht)
      (fun _ ↦ compactSignedNeckCenter_real _ _ _) (fun n ↦ hw j (sel n)) ((hw₀ j).comp ht)
      ((hPivot j).comp ht) ((hW j).comp ht) hAd F hF hLens (ht.eventually hB)
    let σ := sel ∘ ν
    have hR (t : ℝ) (_ht : 0 < t) (hn : (t:ℂ) ∉ F) :
        Tendsto (fun n ↦ m j (σ n) t) atTop (𝓝 x) := by
      have hh := hVal (t:ℂ) ⟨by change 0 ≤ (t:ℂ).im; simp,hn⟩
      simpa only [m,σ,planeRescale,Complex.real_smul,Complex.ofReal_mul,selectedBubbleWindowMap_eq,
        Qs,Rs,PhysicalAffinePacking.refineOriginal,FrozenPayloadPackingTrimmed.refineOriginal,
        FrozenPayloadTrimmedPackingRetains.refineOriginal,s,p₀,root,Function.comp_def] using hh
    obtain ⟨μ,ray,hμ,hNear,hFar,hVal'⟩ :=
      exists_complete_compact_signed_band_positive_ray isCompact_univ F (fun n ↦ m j (σ n))
        (fun _ _ ↦ mem_univ _) hR
    exact ⟨κ ∘ ν ∘ μ,hκ.comp (hν.comp hμ),x,ray,hx,hNear,hFar,hVal'⟩
  have hKeep (j : J) (ψ κ : ℕ → ℕ) (hκ : StrictMono κ) (hh : A j ψ) : A j (ψ ∘ κ) := by
    obtain ⟨x,ray,hx,hNear,hFar,hVal⟩ := hh
    exact ⟨x,ray,hx,hNear,hFar,fun t ht ↦ (hVal t ht).comp hκ.tendsto_atTop⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset J)) (P := A)
    (fun j _ ψ hψ ↦ hStep j ψ hψ) (fun j _ ψ κ hκ hh ↦ hKeep j ψ κ hκ hh)
  choose x ray h using fun j ↦ hAll j (Finset.mem_univ j)
  exact ⟨τ,x,ray,hτ,P.strict.comp hτ,h⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_wide_band_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_root_mixed_wide_band_rays
