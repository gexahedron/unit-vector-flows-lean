module

public import JainFirst.Floer.V4.PairExistence.RoundGraphChordReadoutTail
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
public import JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.GluingSpliceComparison

/-! A common genuine fibre ball for the actual normalized graph-strip
splice, uniformly across its growing overlap. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "SphereProduct" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Features" => (ℝ × (Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ))
local notation "PairFeatures" => 
  ((ℝ × (Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)) ×
   (ℝ × (Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)) × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Adapted" => PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ,Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞

variable (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (U : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))
  (A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ,Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
  {δ : ℝ}
  (S₀ : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
  (S₁ : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ v U))
  (h₀ : S₀.compactTube = roundGraphSpatialCompactTube G φ u T)
  (h₁ : S₁.compactTube = roundGraphSpatialCompactTube G φ v U)

variable (eL eR : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))

local notation "a" => roundGraphSpatialFeatures G φ u T
local notation "b" => roundGraphSpatialFeatures G φ v U
local notation "F₀" => roundGraphChordReadout G φ u A ψ
local notation "F₁" => roundGraphChordReadout G φ v A ψ
local notation "O₀" => roundGraphChordReadoutDomain G φ u A ψ
local notation "O₁" => roundGraphChordReadoutDomain G φ v A ψ
local notation "FV" => compactChordSplice F₀ F₁ eL eR
local notation "K0" => chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁
local notation "N" => chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR

include h₀ h₁ in
/-- Read the compact feature formula as the exact nonlinear physical
splice at any point where the shifted feature pair lies in its chart. -/
theorem roundGraphCompactNeck_eq (ℓ : ℝ) (z : Point)
    (q : PairFeatures) (hq : q =
      (a (stripParameter (z.1+ℓ),chordParameter z.2),
        b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1))
    (hU₀ : (q.1,0) ∈ O₀) (hU₁ : (q.2.1,0) ∈ O₁) (x : Fibre) :
    (fiberDerivative F₀ (q.1,0) = (K0 ℓ z).1) ∧
    (fiberDerivative F₁ (q.2.1,0) = (K0 ℓ z).2) ∧
    FV (q,x) = N ℓ z x := by
  subst q
  have hEval₀ (y : Fibre) := roundGraphChordReadout_eq_actual G φ u T A ψ S₀ h₀ (z+(ℓ,0)) y
  have hEval₁ (y : Fibre) := roundGraphChordReadout_eq_actual G φ v U A ψ S₁ h₁ (z-(ℓ,0)) y
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at hEval₀
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at hEval₁
  have hD₀ := hasFDerivAt_fiberDerivative F₀
    ((((contDiffOn_roundGraphChordReadout G φ u A ψ) _ hU₀).contDiffAt
      ((isOpen_roundGraphChordReadoutDomain G φ u A ψ).mem_nhds hU₀)).differentiableAt (by simp))
  have hD₁ := hasFDerivAt_fiberDerivative F₁
    ((((contDiffOn_roundGraphChordReadout G φ v A ψ) _ hU₁).contDiffAt
      ((isOpen_roundGraphChordReadoutDomain G φ v A ψ).mem_nhds hU₁)).differentiableAt (by simp))
  have hK₀ : fiberDerivative F₀ (a (stripParameter (z.1+ℓ),chordParameter z.2),0) = (K0 ℓ z).1 := by
    rw [← hD₀.fderiv,funext hEval₀]
    rfl
  have hK₁ : fiberDerivative F₁ (b (stripParameter (z.1-ℓ),chordParameter z.2),0) = (K0 ℓ z).2 := by
    rw [← hD₁.fderiv,funext hEval₁]
    rfl
  refine ⟨hK₀,hK₁,?_⟩
  simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,compactChordSpliceJacobian,
    chordSplicedCoordinate,chordSplicedFibreJacobian,hK₀,hK₁,hEval₀,hEval₁,StripGluing.cutoff_neg]

/-- A common radius works for all large neck lengths on an open
feature neighbourhood. Both displacements stay in the original
tubes, while the interpolated displacement stays in the stationary
chart. The two actual finite derivatives supply the alignment. -/
theorem exists_roundGraphCompactNeck_ball
    (r₀ r₁ rChart : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hrChart : 0 < rChart)
    (hLimit₀ : ∀ t : ChordInterval, (a (chordFinish,t),0) ∈ O₀ ∧
      fiberDerivative F₀ (a (chordFinish,t),0) = eL.symm.toContinuousLinearMap ∧ F₀ (a (chordFinish,t),0) = 0)
    (hLimit₁ : ∀ t : ChordInterval, (b (chordStart,t),0) ∈ O₁ ∧
      fiberDerivative F₁ (b (chordStart,t),0) = eR.symm.toContinuousLinearMap ∧ F₁ (b (chordStart,t),0) = 0) :
    ∃ (W : Set PairFeatures) (r : ℝ), IsOpen W ∧ 0 < r ∧
      ContDiffOn ℝ ∞ FV (W ×ˢ ball 0 r) ∧
      (∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ) (t : ChordInterval), |s| ≤ ℓ/2 →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ W) ∧
      ∀ q ∈ W,
        q ∈ compactChordSpliceBase F₀ F₁ O₀ O₁ ∧
        InjOn (fun x : Fibre ↦ FV (q,x)) (ball 0 r) ∧
        ∀ x ∈ ball (0 : Fibre) r,
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)) ∈ O₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)) ∈ O₁ ∧
          (compactChordSpliceLeft F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₀ ∧
          (compactChordSpliceRight F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₁ ∧
          FV (q,x) ∈ ball 0 rChart ∧
          ‖fiberDerivative FV (q,x)-1‖ < 1/2 ∧ (fiberDerivative FV (q,x)).IsInvertible := by
  let L := O₀ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₀
  let R := O₁ ∩ (Prod.snd : Features × Fibre → Fibre) ⁻¹' ball 0 r₁
  have hL : IsOpen L := (isOpen_roundGraphChordReadoutDomain G φ u A ψ).inter (isOpen_ball.preimage continuous_snd)
  have hR : IsOpen R := (isOpen_roundGraphChordReadoutDomain G φ v A ψ).inter (isOpen_ball.preimage continuous_snd)
  let B := compactChordSpliceBase F₀ F₁ L R
  let O : Set (PairFeatures × Fibre) := Prod.fst ⁻¹' B ∩ (compactChordSpliceLeft F₀ F₁ eL eR ⁻¹' L ∩ compactChordSpliceRight F₀ F₁ eL eR ⁻¹' R)
  have hOpen : IsOpen O ∧ ContDiffOn ℝ ∞ FV O :=
    compactChordSplice_open_smooth F₀ F₁ eL eR L R hL hR
      ((contDiffOn_roundGraphChordReadout G φ u A ψ).mono inter_subset_left)
      ((contDiffOn_roundGraphChordReadout G φ v A ψ).mono inter_subset_left)
  let P := O ∩ FV ⁻¹' ball 0 rChart
  have hP : IsOpen P := hOpen.2.continuousOn.isOpen_inter_preimage hOpen.1 isOpen_ball
  let f (w : ChordInterval × ℝ) : PairFeatures :=
    (a (chordFinish,w.1),b (chordStart,w.1),w.2)
  have hf : Continuous f :=
    ((a).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      (((b).continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKp (q : PairFeatures) (hq : q ∈ K) : (q,(0 : Fibre)) ∈ P := by
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,hK₀,hψ₀⟩ := hLimit₀ t
    obtain ⟨h₁,hK₁,hψ₁⟩ := hLimit₁ t
    have hAtL : (a (chordFinish,t),0) ∈ L := ⟨h₀,mem_ball_self hr₀⟩
    have hAtR : (b (chordStart,t),0) ∈ R := ⟨h₁,mem_ball_self hr₁⟩
    refine ⟨⟨⟨hAtL,hAtR,⟨eL.symm,hK₀.symm⟩,⟨eR.symm,hK₁.symm⟩⟩,?_⟩,?_⟩
    · simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,f,map_zero]
        using And.intro hAtL hAtR
    · change FV (f (t,β),0) ∈ ball 0 rChart
      simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
        f,map_zero,hψ₀,hψ₁,smul_zero,add_zero,mem_ball_self hrChart]
  have hKp' : K ×ˢ ({0} : Set Fibre) ⊆ P := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have hx' : x = 0 := hx
    subst x
    exact hKp q hq
  have hUnit (q : PairFeatures) (hq : q ∈ K) : fiberDerivative FV (q,0) = 1 := by
    have hQ := hKp q hq
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,hK₀,_⟩ := hLimit₀ t
    obtain ⟨h₁,hK₁,_⟩ := hLimit₁ t
    exact fiberDerivative_compactChordSplice_eq_one F₀ F₁ eL eR
      ((((contDiffOn_roundGraphChordReadout G φ u A ψ) _ h₀).contDiffAt
        ((isOpen_roundGraphChordReadoutDomain G φ u A ψ).mem_nhds h₀)).differentiableAt (by simp))
      ((((contDiffOn_roundGraphChordReadout G φ v A ψ) _ h₁).contDiffAt
        ((isOpen_roundGraphChordReadoutDomain G φ v A ψ).mem_nhds h₁)).differentiableAt (by simp))
      (((hOpen.2.mono inter_subset_left _ hQ).contDiffAt (hP.mem_nhds hQ)).differentiableAt (by simp)) hK₀ hK₁
  obtain ⟨W,r,hW,hKW,hr,hWO,hInj,hInv⟩ :=
    exists_compact_alignedFibre_radius FV hK hP (hOpen.2.mono inter_subset_left) hKp' hUnit
  have hEventually := eventually_two_compactTails_mem_of_isOpen a b hW
    (fun t β hβ ↦ hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩)
  refine ⟨W,r,hW,hr,hOpen.2.mono (hWO.trans inter_subset_left),?_,?_⟩
  · filter_upwards [hEventually] with ℓ hℓ s t hs
    exact hℓ s t _ hs ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩
  · intro q hq
    have hBase : q ∈ B := (hWO (show (q,0) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,mem_ball_self hr⟩)).1.1
    refine ⟨⟨hBase.1.1,hBase.2.1.1,hBase.2.2⟩,hInj _ hq,fun x hx ↦ ?_⟩
    have hTarget := hWO (show (q,x) ∈ W ×ˢ ball (0 : Fibre) r from ⟨hq,hx⟩)
    exact ⟨hTarget.1.2.1.1,hTarget.1.2.2.1,hTarget.1.2.1.2,hTarget.1.2.2.2,hTarget.2,hInv _ hq _ hx⟩

end JainFirst.Floer.V4
