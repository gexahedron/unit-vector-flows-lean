module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryAlignment
public import JainFirst.Pairwise.TrineSpatialGluingFibreRadius
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
public import JainFirst.Pairwise.NativeLiftedEdgeCollar
public import JainFirst.Pairwise.NativeCylindricalTraceArea
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Uniform displaced feature ball on the original cylindrical neck

Only the finite-dimensional actual endpoint feature faces are compact.
The literal original full cylindrical target and original two component
tubes are unchanged. Both shifted input displacements stay in their
original balls; the computed neck splice is smooth and injective on one
common positive ball. This is a geometric source ball, not a completed
weighted operator estimate or a nonlinear collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)

section Compact
variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Features" => (X × Y × ℝ)

/-- One uniform geometric ball and the exact computed fibre maps. The
cutoff displacement is checked in both component validity domains and in
the fixed chart window, not merely on the zero slice. -/
structure CompactNeckBall (a : C(Square,X)) (b : C(Square,Y))
    (F₀ : X × E → E) (F₁ : Y × E → E) (U₀ : Set (X × E)) (U₁ : Set (Y × E))
    (eL eR : E ≃L[ℝ] E) (r₀ r₁ rChart : ℝ) where
  features : Set Features
  radius : ℝ
  features_isOpen : IsOpen features
  radius_pos : 0 < radius
  smooth : ContDiffOn ℝ ∞ (compactChordSplice F₀ F₁ eL eR) (features ×ˢ ball 0 radius)
  endpoint_features : ∀ t β, β ∈ Icc (0 : ℝ) 1 → (a (chordFinish,t),b (chordStart,t),β) ∈ features
  endpoint_left_frame : ∀ t,
    (fiberDerivative F₀ (a (chordFinish,t),0)).comp eL.toContinuousLinearMap = 1
  endpoint_right_frame : ∀ t,
    (fiberDerivative F₁ (b (chordStart,t),0)).comp eR.toContinuousLinearMap = 1
  endpoint_value : ∀ t β, β ∈ Icc (0 : ℝ) 1 →
    compactChordSplice F₀ F₁ eL eR ((a (chordFinish,t),b (chordStart,t),β),0) = 0
  endpoint_jacobian : ∀ t β, β ∈ Icc (0 : ℝ) 1 →
    fiberDerivative (compactChordSplice F₀ F₁ eL eR)
      ((a (chordFinish,t),b (chordStart,t),β),0) = 1
  tail_features : ∃ T ≥ (0 : ℝ), ∀ (ℓ s : ℝ) (t : ChordInterval),
    |s| ≤ ℓ-T →
      (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ features
  base_domain : ∀ q ∈ features, q ∈ compactChordSpliceBase F₀ F₁ U₀ U₁
  fibre_injective : ∀ q ∈ features,
    InjOn (fun x : E ↦ compactChordSplice F₀ F₁ eL eR (q,x)) (ball 0 radius)
  displaced : ∀ q ∈ features, ∀ x ∈ ball (0 : E) radius,
    compactChordSpliceLeft F₀ F₁ eL eR (q,x) ∈ U₀ ∧
    compactChordSpliceRight F₀ F₁ eL eR (q,x) ∈ U₁ ∧
    (compactChordSpliceLeft F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₀ ∧
    (compactChordSpliceRight F₀ F₁ eL eR (q,x)).2 ∈ ball 0 r₁ ∧
    compactChordSplice F₀ F₁ eL eR (q,x) ∈ ball 0 rChart ∧
    (fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,x)).IsInvertible

private theorem aligned_fibre_invertible (L : E →L[ℝ] E) (e : E ≃L[ℝ] E)
    (h : L.comp e.toContinuousLinearMap = 1) : L.IsInvertible := by
  refine ⟨e.symm,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have h' := DFunLike.congr_fun h (e.symm x)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,one_apply_eq_self] using h'.symm

/-- Construct the common ball from the actual aligned zero Jacobians.
The fixed trim gives the entire growing region, not just fixed |
s|≤1 or a varying, sequence-dependent radius. -/
theorem exists_compactNeckBall
    (a : C(Square,X)) (b : C(Square,Y))
    (F₀ : X × E → E) (F₁ : Y × E → E) (U₀ : Set (X × E)) (U₁ : Set (Y × E))
    (eL eR : E ≃L[ℝ] E) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    {r₀ r₁ rChart : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hrChart : 0 < rChart)
    (hEnd₀ : ∀ t, let q := (a (chordFinish,t),(0 : E));
      q ∈ U₀ ∧ F₀ q = 0 ∧ (fiberDerivative F₀ q).comp eL.toContinuousLinearMap = 1)
    (hEnd₁ : ∀ t, let q := (b (chordStart,t),(0 : E));
      q ∈ U₁ ∧ F₁ q = 0 ∧ (fiberDerivative F₁ q).comp eR.toContinuousLinearMap = 1) :
    Nonempty (CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart) := by
  let FV := compactChordSplice F₀ F₁ eL eR
  let L := U₀ ∩ (Prod.snd : X × E → E) ⁻¹' ball 0 r₀
  let R := U₁ ∩ (Prod.snd : Y × E → E) ⁻¹' ball 0 r₁
  have hL : IsOpen L := hU₀.inter (isOpen_ball.preimage continuous_snd)
  have hR : IsOpen R := hU₁.inter (isOpen_ball.preimage continuous_snd)
  let B := compactChordSpliceBase F₀ F₁ L R
  let O : Set (Features × E) := Prod.fst ⁻¹' B ∩
    (compactChordSpliceLeft F₀ F₁ eL eR ⁻¹' L ∩ compactChordSpliceRight F₀ F₁ eL eR ⁻¹' R)
  have hOpen : IsOpen O ∧ ContDiffOn ℝ ∞ FV O :=
    compactChordSplice_open_smooth F₀ F₁ eL eR L R hL hR
      (hF₀.mono inter_subset_left) (hF₁.mono inter_subset_left)
  let Ω := O ∩ FV ⁻¹' ball 0 rChart
  have hΩ : IsOpen Ω := hOpen.2.continuousOn.isOpen_inter_preimage hOpen.1 isOpen_ball
  let f (w : ChordInterval × ℝ) : Features :=
    (a (chordFinish,w.1),b (chordStart,w.1),w.2)
  have hf : Continuous f :=
    (a.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((b.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKp (q : Features) (hq : q ∈ K) : (q,(0 : E)) ∈ Ω := by
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,hψ₀,hA₀⟩ := hEnd₀ t
    obtain ⟨h₁,hψ₁,hA₁⟩ := hEnd₁ t
    have hAtL : (a (chordFinish,t),0) ∈ L := ⟨h₀,mem_ball_self hr₀⟩
    have hAtR : (b (chordStart,t),0) ∈ R := ⟨h₁,mem_ball_self hr₁⟩
    refine ⟨⟨⟨hAtL,hAtR,aligned_fibre_invertible _ eL hA₀,
      aligned_fibre_invertible _ eR hA₁⟩,?_⟩,?_⟩
    · simpa only [mem_inter_iff,mem_preimage,compactChordSpliceLeft,compactChordSpliceRight,f,map_zero]
        using And.intro hAtL hAtR
    · change FV (f (t,β),0) ∈ ball 0 rChart
      change F₀ (a (chordFinish,t),0) = 0 at hψ₀
      change F₁ (b (chordStart,t),0) = 0 at hψ₁
      simp only [FV,compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
        f,map_zero,hψ₀,hψ₁,smul_zero,add_zero,mem_ball_self hrChart]
  have hKΩ : K ×ˢ ({0} : Set E) ⊆ Ω := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have hx' : x = 0 := hx
    subst x
    exact hKp q hq
  have hIdentity (q : Features) (hq : q ∈ K) : fiberDerivative FV (q,0) = 1 := by
    have hQ := hKp q hq
    rcases hq with ⟨⟨t,β⟩,_,rfl⟩
    obtain ⟨h₀,_,hA₀⟩ := hEnd₀ t
    obtain ⟨h₁,_,hA₁⟩ := hEnd₁ t
    have hDL := ((hF₀ _ h₀).contDiffAt (hU₀.mem_nhds h₀)).differentiableAt (by simp)
    have hDR := ((hF₁ _ h₁).contDiffAt (hU₁.mem_nhds h₁)).differentiableAt (by simp)
    have hD := (((hOpen.2.mono inter_subset_left) _ hQ).contDiffAt
      (hΩ.mem_nhds hQ)).differentiableAt (by simp)
    rw [fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR hDL hDR hD
      (aligned_fibre_invertible _ eL hA₀) (aligned_fibre_invertible _ eR hA₁)]
    have hJac : compactChordSpliceJacobian F₀ F₁ eL eR (f (t,β)) = 1 := by
      change β • (fiberDerivative F₀ (a (chordFinish,t),0)).comp eL.toContinuousLinearMap +
        (1-β) • (fiberDerivative F₁ (b (chordStart,t),0)).comp eR.toContinuousLinearMap = _
      rw [hA₀,hA₁,← add_smul]
      simp
    exact hJac
  have hInvertible (q : Features) (hq : q ∈ K) : (fiberDerivative FV (q,0)).IsInvertible := by
    rw [hIdentity q hq]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  obtain ⟨W,r,hW,hKW,hr,hWO,hInj,hInv⟩ :=
    TrineGluing.exists_compact_invertibleFibre_radius FV hK hΩ
      (hOpen.2.mono inter_subset_left) hKΩ hInvertible
  have hEnd (t : ChordInterval) (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) :
      (a (chordFinish,t),b (chordStart,t),β) ∈ W :=
    hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩
  obtain ⟨T,hT,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hW hEnd
  refine ⟨{
    features := W
    radius := r
    features_isOpen := hW
    radius_pos := hr
    smooth := hOpen.2.mono (hWO.trans inter_subset_left)
    endpoint_features := hEnd
    endpoint_left_frame := fun t ↦ (hEnd₀ t).2.2
    endpoint_right_frame := fun t ↦ (hEnd₁ t).2.2
    endpoint_value := fun t β _ ↦ by
      have hA := (hEnd₀ t).2.1
      have hB := (hEnd₁ t).2.1
      change F₀ (a (chordFinish,t),0) = 0 at hA
      change F₁ (b (chordStart,t),0) = 0 at hB
      simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
        map_zero,hA,hB,smul_zero,add_zero]
    endpoint_jacobian := fun t β hβ ↦ hIdentity _ ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩
    tail_features := ⟨T,hT,fun ℓ s t hs ↦ hTrim ℓ s t _ hs
      ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩⟩
    base_domain := ?_
    fibre_injective := hInj
    displaced := ?_ }⟩
  · intro q hq
    have hBase : q ∈ B := (hWO (show (q,0) ∈ W ×ˢ ball (0 : E) r from
      ⟨hq,mem_ball_self hr⟩)).1.1
    exact ⟨hBase.1.1,hBase.2.1.1,hBase.2.2⟩
  · intro q hq x hx
    have hTarget := hWO (show (q,x) ∈ W ×ˢ ball (0 : E) r from ⟨hq,hx⟩)
    exact ⟨hTarget.1.2.1.1,hTarget.1.2.2.1,hTarget.1.2.1.2,hTarget.1.2.2.2,
      hTarget.2,hInv _ hq _ hx⟩
end Compact

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryNeckBallExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "FeatureAmbient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

/-- The actual selected native pair supplies the displaced common neck
ball. Its original physical frame/tube features are retained verbatim.
No separate end-alignment, coordinate-smoothness, alternative selector,
or compact ambient assumption is an input. -/
theorem exists_selected_original_compactNeckBall
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0) :
    let i := cobordismFixedBoundary_fullAmbientInclusion D
    let L := family D j₀ j₁ hRange₀ hRange₁ selection u
    let R := family D j₀ j₁ hRange₀ hRange₁ selection v
    let a := cobordismFixedBoundaryFeature i u.map L.frame.matrix
    let b := cobordismFixedBoundaryFeature i v.map R.frame.matrix
    ∃ (eL eR : Fibre ≃L[ℝ] Fibre) (O₀ : Set FeatureAmbient) (ν₀ : FeatureAmbient → Xₘ D)
      (O₁ : Set FeatureAmbient) (ν₁ : FeatureAmbient → Xₘ D) (rChart : ℝ),
      let F₀ := FeatureReadout.readout i j₀ j₁ u.map L.frame.matrix L.tube ψ ν₀
      let F₁ := FeatureReadout.readout i j₀ j₁ v.map R.frame.matrix R.tube ψ ν₁
      let U₀ := FeatureReadout.domain i j₀ j₁ u.map L.frame.matrix L.tube ψ ν₀ O₀
      let U₁ := FeatureReadout.domain i j₀ j₁ v.map R.frame.matrix R.tube ψ ν₁ O₁
      0 < rChart ∧ ball (0 : Fibre) rChart ⊆ ψ.target ∧
      IsOpen U₀ ∧ IsOpen U₁ ∧ ContDiffOn ℝ ∞ F₀ U₀ ∧ ContDiffOn ℝ ∞ F₁ U₁ ∧
      (∀ q x, x ∈ ball (0 : Fibre) L.tube.radius → F₀ (a q,x) = ψ (L.tube.tube (q,x))) ∧
      (∀ q x, x ∈ ball (0 : Fibre) R.tube.radius → F₁ (b q,x) = ψ (R.tube.tube (q,x))) ∧
      (∀ q x, x ∈ ball (0 : Fibre) L.tube.radius → (a q,x) ∈ U₀ → L.tube.tube (q,x) ∈ ψ.source) ∧
      (∀ q x, x ∈ ball (0 : Fibre) R.tube.radius → (b q,x) ∈ U₁ → R.tube.tube (q,x) ∈ ψ.source) ∧
      Nonempty (CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR L.tube.radius R.tube.radius rChart) := by
  intro i L R a b
  obtain ⟨O₀,ν₀,_,_,_,hLeft₀,hU₀,hF₀,hEq₀,hDom₀⟩ :=
    FeatureReadout.exists_original_chart_feature_readout i j₀ j₁ u.map L.frame.matrix L.tube ψ
  obtain ⟨O₁,ν₁,_,_,_,hLeft₁,hU₁,hF₁,hEq₁,hDom₁⟩ :=
    FeatureReadout.exists_original_chart_feature_readout i j₀ j₁ v.map R.frame.matrix R.tube ψ
  let F₀ := FeatureReadout.readout i j₀ j₁ u.map L.frame.matrix L.tube ψ ν₀
  let F₁ := FeatureReadout.readout i j₀ j₁ v.map R.frame.matrix R.tube ψ ν₁
  let U₀ := FeatureReadout.domain i j₀ j₁ u.map L.frame.matrix L.tube ψ ν₀ O₀
  let U₁ := FeatureReadout.domain i j₀ j₁ v.map R.frame.matrix R.tube ψ ν₁ O₁
  obtain ⟨eL,eR,hAlign⟩ := selected_middle_frames_align D j₀ j₁ hRange₀ hRange₁ selection hZero u v ψ hx
  have hU (t : ChordInterval) : u.map (chordFinish,t) = middle.val chordStart :=
    (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hV (t : ChordInterval) : v.map (chordStart,t) = middle.val chordStart :=
    (v.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hChartEq (p q : Xₘ D) (hp : p ∈ ψ.source) (hq : q ∈ ψ.source) (h : p = q) :
      (partialChartFrame ψ p hp : Fibre ≃L[ℝ] Fibre) = partialChartFrame ψ q hq := by
    subst q
    rfl
  have hEnd₀ (t : ChordInterval) : let q := (a (chordFinish,t),(0 : Fibre));
      q ∈ U₀ ∧ F₀ q = 0 ∧ (fiberDerivative F₀ q).comp eL.toContinuousLinearMap = 1 := by
    have hsrc : u.map (chordFinish,t) ∈ ψ.source := by rw [hU]; exact hx
    have h0 : (0 : Fibre) ∈ ball 0 L.tube.radius := mem_ball_self L.tube.radius_pos
    have hDom : (a (chordFinish,t),(0 : Fibre)) ∈ U₀ :=
      hDom₀ _ _ h0 (by rw [L.tube.center_eq]; exact hsrc)
    refine ⟨hDom,?_,?_⟩
    · rw [show F₀ (a (chordFinish,t),0) = _ from hEq₀ _ _ h0,L.tube.center_eq,hU,hZeroψ]
    · apply ContinuousLinearMap.ext
      intro x
      change fiberDerivative F₀ (a (chordFinish,t),0) (eL x) = x
      have hd := FeatureReadout.chartFeature_fibreDerivative_atCenter i j₀ j₁ u.map
        L.frame.matrix L.tube ψ ν₀ hLeft₀ O₀ hU₀ hF₀ (chordFinish,t) hDom
        L.frame.frame L.frame.matrix_eq hsrc (eL x)
      rw [hd]
      exact (DFunLike.congr_fun (hChartEq _ _ hsrc hx (hU t))
        (show Fibre from L.frame.frame (chordFinish,t) (eL x))).trans (hAlign t x).1
  have hEnd₁ (t : ChordInterval) : let q := (b (chordStart,t),(0 : Fibre));
      q ∈ U₁ ∧ F₁ q = 0 ∧ (fiberDerivative F₁ q).comp eR.toContinuousLinearMap = 1 := by
    have hsrc : v.map (chordStart,t) ∈ ψ.source := by rw [hV]; exact hx
    have h0 : (0 : Fibre) ∈ ball 0 R.tube.radius := mem_ball_self R.tube.radius_pos
    have hDom : (b (chordStart,t),(0 : Fibre)) ∈ U₁ :=
      hDom₁ _ _ h0 (by rw [R.tube.center_eq]; exact hsrc)
    refine ⟨hDom,?_,?_⟩
    · rw [show F₁ (b (chordStart,t),0) = _ from hEq₁ _ _ h0,R.tube.center_eq,hV,hZeroψ]
    · apply ContinuousLinearMap.ext
      intro x
      change fiberDerivative F₁ (b (chordStart,t),0) (eR x) = x
      have hd := FeatureReadout.chartFeature_fibreDerivative_atCenter i j₀ j₁ v.map
        R.frame.matrix R.tube ψ ν₁ hLeft₁ O₁ hU₁ hF₁ (chordStart,t) hDom
        R.frame.frame R.frame.matrix_eq hsrc (eR x)
      rw [hd]
      exact (DFunLike.congr_fun (hChartEq _ _ hsrc hx (hV t))
        (show Fibre from R.frame.frame (chordStart,t) (eR x))).trans (hAlign t x).2
  have hT : (0 : Fibre) ∈ ψ.target := hZeroψ ▸ ψ.map_source hx
  obtain ⟨rChart,hrChart,hChart⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hT)
  refine ⟨eL,eR,O₀,ν₀,O₁,ν₁,rChart,hrChart,hChart,hU₀,hU₁,hF₀,hF₁,hEq₀,hEq₁,?_,?_,?_⟩
  · intro q x hx hDom
    have h := hDom.2
    change ν₀ (L.tube.smoothReadout (a q,x)) ∈ ψ.source at h
    rw [← L.tube.exact_readout q x hx,hLeft₀] at h
    exact h
  · intro q x hx hDom
    have h := hDom.2
    change ν₁ (R.tube.smoothReadout (b q,x)) ∈ ψ.source at h
    rw [← R.tube.exact_readout q x hx,hLeft₁] at h
    exact h
  · exact exists_compactNeckBall a b F₀ F₁ U₀ U₁ eL eR hU₀ hU₁ hF₀ hF₁
      L.tube.radius_pos R.tube.radius_pos hrChart hEnd₀ hEnd₁

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
