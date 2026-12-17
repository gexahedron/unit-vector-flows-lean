module

public import JainFirst.Pairwise.TrineHeightGluingMiddle
public import JainFirst.Pairwise.TrineSpatialGluingFibreRadius
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood

/-!
# Nonlinear neck domains with retained physical frame choices

The fixed component alignments are kept in the conclusion used by the
nonlinear and linear constructions. The open neck domain contains every
stationary feature, as well as all sufficiently long actual middle necks.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

/-- Exact limiting identities for the two physical chord readouts. -/
@[expose] def TrineGluingAlignedMiddle
    (D : StripData trineProductForm)
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre) : Prop :=
  ∀ t : ChordInterval,
    (trineSpatialFeatures u.map T (chordFinish, t), (0 : Fibre)) ∈
      trineGluingChordReadoutDomain u.map D ψ ∧
    (trineSpatialFeatures v.map S (chordStart, t), (0 : Fibre)) ∈
      trineGluingChordReadoutDomain v.map D ψ ∧
    trineGluingChordReadout u.map D ψ (trineSpatialFeatures u.map T (chordFinish, t), 0) = 0 ∧
    trineGluingChordReadout v.map D ψ (trineSpatialFeatures v.map S (chordStart, t), 0) = 0 ∧
    (fiberDerivative (trineGluingChordReadout u.map D ψ)
      (trineSpatialFeatures u.map T (chordFinish, t), 0)).IsInvertible ∧
    (fiberDerivative (trineGluingChordReadout v.map D ψ)
      (trineSpatialFeatures v.map S (chordStart, t), 0)).IsInvertible ∧
    (fiberDerivative (trineGluingChordReadout u.map D ψ)
      (trineSpatialFeatures u.map T (chordFinish, t), 0)).comp eL.toContinuousLinearMap =
        (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap ∧
    (fiberDerivative (trineGluingChordReadout v.map D ψ)
      (trineSpatialFeatures v.map S (chordStart, t), 0)).comp eR.toContinuousLinearMap =
        (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap

/-- The actual fixed alignment produces one injective displacement ball.
The retained stationary-feature inclusion makes subsequent uniform
coefficient and inverse-frame estimates use these same frame choices. -/
theorem exists_trineHeight_compactNeck_ball_of_alignment
    (D : StripData trineProductForm)
    (input middle output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)
    (hMiddle : TrineGluingAlignedMiddle D u v T S ψ eL eR)
    (r₀ r₁ rChart : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hrChart : 0 < rChart) :
    let a := trineSpatialFeatures u.map T
    let b := trineSpatialFeatures v.map S
    let F₀ := trineGluingChordReadout u.map D ψ
    let F₁ := trineGluingChordReadout v.map D ψ
    let O₀ := trineGluingChordReadoutDomain u.map D ψ
    let O₁ := trineGluingChordReadoutDomain v.map D ψ
    ∃ (W : Set PairFeatures) (r : ℝ), IsOpen W ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (compactChordSplice F₀ F₁ eL eR) (W ×ˢ ball 0 r) ∧
      (∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
        (a (chordFinish,t),b (chordStart,t),β) ∈ W) ∧
      (∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ) (t : ChordInterval), |s| ≤ ℓ/2 →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ W) ∧
      ∀ q ∈ W,
        q ∈ compactChordSpliceBase F₀ F₁ O₀ O₁ ∧
        InjOn (fun x : Fibre ↦ compactChordSplice F₀ F₁ eL eR (q,x)) (ball 0 r) ∧
        ∀ x ∈ ball (0 : Fibre) r,
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)) ∈ O₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)) ∈ O₁ ∧
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₁ ∧
          compactChordSplice F₀ F₁ eL eR (q,x) ∈ ball 0 rChart ∧
          (fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,x)).IsInvertible := by
  intro a b F₀ F₁ O₀ O₁
  let FV := compactChordSplice F₀ F₁ eL eR

  let L := O₀ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₀
  let R := O₁ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₁
  have hL : IsOpen L := (isOpen_trineGluingChordReadoutDomain u.map D ψ).inter (isOpen_ball.preimage continuous_snd)
  have hR : IsOpen R := (isOpen_trineGluingChordReadoutDomain v.map D ψ).inter (isOpen_ball.preimage continuous_snd)
  let B := compactChordSpliceBase F₀ F₁ L R
  let O : Set (PairFeatures × Fibre) := Prod.fst ⁻¹' B ∩ (compactChordSpliceLeft F₀ F₁ eL eR ⁻¹' L ∩ compactChordSpliceRight F₀ F₁ eL eR ⁻¹' R)
  have hOpen : IsOpen O ∧ ContDiffOn ℝ ∞ FV O :=
    compactChordSplice_open_smooth F₀ F₁ eL eR L R hL hR
      ((contDiffOn_trineGluingChordReadout u.map D ψ).mono inter_subset_left)
      ((contDiffOn_trineGluingChordReadout v.map D ψ).mono inter_subset_left)
  let Ω := O ∩ FV ⁻¹' ball 0 rChart
  have hP : IsOpen Ω := hOpen.2.continuousOn.isOpen_inter_preimage hOpen.1 isOpen_ball
  let f (w : ChordInterval × ℝ) : PairFeatures :=
    (a (chordFinish,w.1),b (chordStart,w.1),w.2)
  have hf : Continuous f :=
    ((a).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      (((b).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKp (q : PairFeatures) (hq : q ∈ K) : (q,(0 : Fibre)) ∈ Ω := by
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀, h₁, hψ₀, hψ₁, hK₀, hK₁, _, _⟩ := hMiddle t
    have hAtL : (a (chordFinish,t),0) ∈ L := ⟨h₀,mem_ball_self hr₀⟩
    have hAtR : (b (chordStart,t),0) ∈ R := ⟨h₁,mem_ball_self hr₁⟩
    refine ⟨⟨⟨hAtL,hAtR,hK₀,hK₁⟩,?_⟩,?_⟩
    · simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,f,map_zero]
        using And.intro hAtL hAtR
    · change FV (f (t,β),0) ∈ ball 0 rChart
      change F₀ (a (chordFinish, t), 0) = 0 at hψ₀
      change F₁ (b (chordStart, t), 0) = 0 at hψ₁
      simp only [FV,compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
        f,map_zero,hψ₀,hψ₁,smul_zero,add_zero,mem_ball_self hrChart]
  have hKp' : K ×ˢ ({0} : Set Fibre) ⊆ Ω := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have hx' : x = 0 := hx
    subst x
    exact hKp q hq
  have hInvertible (q : PairFeatures) (hq : q ∈ K) : (fiberDerivative FV (q,0)).IsInvertible := by
    have hQ := hKp q hq
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,h₁,_,_,hK₀,hK₁,hAlign₀,hAlign₁⟩ := hMiddle t
    rw [TrineGluing.fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR
      (f (t, β))
      ((((contDiffOn_trineGluingChordReadout u.map D ψ) _ h₀).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain u.map D ψ).mem_nhds h₀)).differentiableAt (by simp))
      ((((contDiffOn_trineGluingChordReadout v.map D ψ) _ h₁).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain v.map D ψ).mem_nhds h₁)).differentiableAt (by simp))
      (((hOpen.2.mono inter_subset_left _ hQ).contDiffAt (hP.mem_nhds hQ)).differentiableAt (by simp)) hK₀ hK₁]
    have hJac : compactChordSpliceJacobian F₀ F₁ eL eR (f (t, β)) =
        (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap := by
      change β • (fiberDerivative F₀ (a (chordFinish, t), 0)).comp eL.toContinuousLinearMap +
        (1-β) • (fiberDerivative F₁ (b (chordStart, t), 0)).comp eR.toContinuousLinearMap = _
      rw [hAlign₀, hAlign₁, ← add_smul]
      simp
    rw [hJac]
    exact ⟨trineSpatialInverseFlowEquiv D (middle.val chordStart) t, rfl⟩
  obtain ⟨W,r,hW,hKW,hr,hWO,hInj,hInv⟩ :=
    TrineGluing.exists_compact_invertibleFibre_radius FV hK hP (hOpen.2.mono inter_subset_left) hKp' hInvertible
  have hEventually := eventually_two_compactTails_mem_of_isOpen a b hW
    (fun t β hβ ↦ hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩)
  refine ⟨W,r,hW,hr,hOpen.2.mono (hWO.trans inter_subset_left),
    (fun t β hβ ↦ hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩),?_,?_⟩
  · filter_upwards [hEventually] with ℓ hℓ s t hs
    exact hℓ s t _ hs ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩
  · intro q hq
    have hBase : q ∈ B := (hWO (show (q,0) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,mem_ball_self hr⟩)).1.1
    refine ⟨⟨hBase.1.1,hBase.2.1.1,hBase.2.2⟩,hInj _ hq,fun x hx ↦ ?_⟩
    have hTarget := hWO (show (q,x) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,hx⟩)
    exact ⟨hTarget.1.2.1.1,hTarget.1.2.2.1,hTarget.1.2.1.2,hTarget.1.2.2.2,hTarget.2,hInv _ hq _ hx⟩


end JainFirst.Pairwise.TrineAmbient
