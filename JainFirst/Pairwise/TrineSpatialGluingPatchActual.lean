module

public import JainFirst.Pairwise.TrineSpatialGluingPatchMaps
public import JainFirst.Pairwise.TrineSpatialWeightedCoverage
public import JainFirst.Pairwise.TrineHeightGluingPatchTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!+# Uniform patch maps for the original trine splice

The original component feature backgrounds and the retained compact
middle neighbourhood give the actual bounded patch maps. The only
coordinate identities used below are the literal fibre-Jacobian and
trace readbacks proved by the physical splice-tube construction.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.StripGluing

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 160000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => Features × Features × ℝ
local notation "hσ" => isSymplectic_trineProductForm
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "time" side => (if side = true then (1 : ℝ) else 0)

/-- The actual finite splice and original bounded feature jets supply
all four uniform frame bounds required by the fixed-weight inverse. -/
theorem exists_trineSpatial_uniform_gluingFrame_bounds
    (A : StripData trineProductForm) {δ : ℝ}
    {input middle output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (U : StripProductTransport (trineSpatialIndexedMap v.map))
    (S₀ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S₁ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes v.map U (trineSpatialStripEdges v)))
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)
    (background₀ background₁ : Point →ᵇ TrineSpatialJetFeatures)
    (hJet₀ : ∀ z ∈ Floer.closedStrip, background₀ z = trineSpatialResidualJetAt u.map T z)
    (hJet₁ : ∀ z ∈ Floer.closedStrip, background₁ z = trineSpatialResidualJetAt v.map U z)
    {r : ℝ} (hr : 0 < r) {W : Set PairFeatures} (hW : IsOpen W)
    (hDiff : ContDiffOn ℝ ∞
      (compactChordSplice (trineGluingChordReadout u.map A ψ) (trineGluingChordReadout v.map A ψ) eL eR)
      (W ×ˢ ball 0 r))
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (trineSpatialFeatures u.map T (chordFinish,t),trineSpatialFeatures v.map U (chordStart,t),β) ∈ W)
    (hFiniteInv : ∀ q ∈ W,
      (fiberDerivative (compactChordSplice (trineGluingChordReadout u.map A ψ)
        (trineGluingChordReadout v.map A ψ) eL eR) (q,0)).IsInvertible)
    (hRead : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
      chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z =
        fiberDerivative (compactChordSplice (trineGluingChordReadout u.map A ψ)
          (trineGluingChordReadout v.map A ψ) eL eR)
          ((trineSpatialFeatures u.map T (stripParameter (z.1+ℓ),chordParameter z.2),
            trineSpatialFeatures v.map U (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1),0)) :
    ∃ M₀ M₁ M₂ M₃ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ᶠ ℓ : ℝ in atTop,
      let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
      ContDiffOn ℝ ∞ J (spatialSpliceFramePatch ℓ 1 ∩ Floer.closedStrip) ∧
      (∀ z ∈ spatialSpliceFramePatch ℓ 1 ∩ Floer.closedStrip, (J z).IsInvertible) ∧
      ∀ i, ∀ z ∈ spatialSpliceFramePatch ℓ i ∩ Floer.openStrip,
        ‖spatialSpliceToWholeFrame eL eR J i z‖ ≤ M₀ ∧
        ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR J i) z‖ ≤ M₁ ∧
        ‖spatialSpliceFromWholeFrame eL eR J i z‖ ≤ M₂ ∧
        ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR J i) z‖ ≤ M₃ := by
  let F := compactChordSplice (trineGluingChordReadout u.map A ψ)
    (trineGluingChordReadout v.map A ψ) eL eR
  let K := fun q : PairFeatures ↦ fiberDerivative F (q,0)
  have hK : ContDiffOn ℝ ∞ K W := by
    have hd : ContDiffOn ℝ ∞ (fiberDerivative F) (W ×ˢ ball 0 r) :=
      (hDiff.fderiv_of_isOpen (hW.prod isOpen_ball) (by simp)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ PairFeatures Fibre))
    exact hd.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hq ↦ ⟨hq,mem_ball_self hr⟩)
  have hRead' : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
      chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z =
        K (spatialSpliceMiddleFeature
          (fun w : Point ↦ trineSpatialFeatures u.map T (stripParameter w.1,chordParameter w.2))
          (fun w : Point ↦ trineSpatialFeatures v.map U (stripParameter w.1,chordParameter w.2)) ℓ z) := by
    filter_upwards [hRead] with ℓ hℓ z hz hs
    simpa only [K,F,spatialSpliceMiddleFeature,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      add_zero,sub_zero] using hℓ z hz hs
  obtain ⟨C,hC,D,hD,hFrames⟩ := TrineGluing.exists_uniform_spatialSplice_middleFrame_bounds
    (trineSpatialFeatures u.map T) (trineSpatialFeatures v.map U) K
    (chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR)
    hW hK hEnd (fun t β hβ ↦ hFiniteInv _ (hEnd t β hβ))
    (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
    (contDiffOn_trineSpatialResidualFeatureMap v.map U v.smooth)
    (fun z hz ↦ norm_fderivWithin_trineSpatialResidualFeatureMap_le u.map T background₀ hJet₀ hz)
    (fun z hz ↦ norm_fderivWithin_trineSpatialResidualFeatureMap_le v.map U background₁ hJet₁ hz) hRead'
  let M₀ := max ‖eL.symm.toContinuousLinearMap‖ (max C ‖eR.symm.toContinuousLinearMap‖)
  let M₂ := max ‖eL.toContinuousLinearMap‖ (max C ‖eR.toContinuousLinearMap‖)
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (le_max_left _ _)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨M₀,D,M₂,D,hM₀,hD,hM₂,hD,?_⟩
  filter_upwards [hFrames] with ℓ hℓ
  exact ⟨hℓ.1,hℓ.2.1,TrineGluing.spatialSplice_threeFrame_norms_of_middle_bounds
    eL eR (chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ) ℓ hD hℓ.2.2⟩

/-- The retained finite middle domain and the original component feature
backgrounds construct genuine uniformly bounded trace-preserving patch
and cut maps for the actual physical trine splice. -/
theorem exists_trineSpatial_uniform_gluingPatches
    (A : StripData trineProductForm) {δ : ℝ}
    {input middle output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (U : StripProductTransport (trineSpatialIndexedMap v.map))
    (S₀ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S₁ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes v.map U (trineSpatialStripEdges v)))
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre) (B : Bool → Submodule ℝ Fibre)
    (background₀ background₁ : Point →ᵇ TrineSpatialJetFeatures)
    (hJet₀ : ∀ z ∈ Floer.closedStrip, background₀ z = trineSpatialResidualJetAt u.map T z)
    (hJet₁ : ∀ z ∈ Floer.closedStrip, background₁ z = trineSpatialResidualJetAt v.map U z)
    {r : ℝ} (hr : 0 < r) {W : Set PairFeatures} (hW : IsOpen W)
    (hDiff : ContDiffOn ℝ ∞
      (compactChordSplice (trineGluingChordReadout u.map A ψ) (trineGluingChordReadout v.map A ψ) eL eR)
      (W ×ˢ ball 0 r))
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (trineSpatialFeatures u.map T (chordFinish,t),trineSpatialFeatures v.map U (chordStart,t),β) ∈ W)
    (hFiniteInv : ∀ q ∈ W,
      (fiberDerivative (compactChordSplice (trineGluingChordReadout u.map A ψ)
        (trineGluingChordReadout v.map A ψ) eL eR) (q,0)).IsInvertible)
    (hRead : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
      chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z =
        fiberDerivative (compactChordSplice (trineGluingChordReadout u.map A ψ)
          (trineGluingChordReadout v.map A ψ) eL eR)
          ((trineSpatialFeatures u.map T (stripParameter (z.1+ℓ),chordParameter z.2),
            trineSpatialFeatures v.map U (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1),0))
    (hPlane : ∀ᶠ ℓ : ℝ in atTop, ∀ side s, |s| ≤ ℓ/2 →
      chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s =
        (B side).comap (chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ (s,time side)).toLinearMap)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
      let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
      let P := spatialSpliceModelPlanes (trineSpatialPlanes u.map T (trineSpatialStripEdges u))
        (trineSpatialPlanes v.map U (trineSpatialStripEdges v)) B ℓ
      let Q := chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ
      ∃ (b : ∀ i, StripFibreMap (P i) Q) (c : ∀ i, StripFibreMap Q (P i)),
        (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight ℓ i z.1 • spatialSpliceToWholeFrame eL eR J i z) ∧
        (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight ℓ i z.1 • spatialSpliceFromWholeFrame eL eR J i z) ∧
        (∀ᵐ z ∂ν, ∀ x : Fibre, ∑ i, (b i).toFun z ((c i).toFun z x) = x) ∧
        ∀ i, ‖(b i).sourceMap 0 p‖ ≤ B₀ ∧ ‖(c i).targetMap p‖ ≤ B₁ := by
  obtain ⟨M₀,M₁,M₂,M₃,hM₀,hM₁,hM₂,hM₃,hFrames⟩ :=
    exists_trineSpatial_uniform_gluingFrame_bounds A u v T U S₀ S₁ ψ eL eR
      background₀ background₁ hJet₀ hJet₁ hr hW hDiff hEnd hFiniteInv hRead
  refine ⟨M₀+M₁+(64*cutoffDerivativeBound)*M₀,?_,M₂,hM₂,?_⟩
  · exact add_nonneg (add_nonneg hM₀ hM₁)
      (mul_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hM₀)
  · filter_upwards [hFrames,hPlane,eventually_ge_atTop (16 : ℝ)] with ℓ hℓ hTrace hLong
    exact exists_spatialSplice_threeFibreMaps A (hσ).isNondegenerate ψ S₀ S₁ eL eR B
      hLong hTrace hℓ.1 hℓ.2.1 hM₀ hM₁ hM₂ hM₃
      (fun i z hz ↦ (hℓ.2.2 i z hz).1)
      (fun i z hz ↦ (hℓ.2.2 i z hz).2.1)
      (fun i z hz ↦ (hℓ.2.2 i z hz).2.2.1)
      (fun i z hz ↦ (hℓ.2.2 i z hz).2.2.2) p

end JainFirst.Pairwise.TrineAmbient
