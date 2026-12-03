module

public import JainFirst.Pairwise.TrineHeightGluingOffsetData
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames

/-!
# Exponentially small offsets for all actual long-neck tubes

The rate is chosen before the compatible datum. The prefactor is uniform
over the neck length and over all tube witnesses with the same retained
finite geometry. Both the original growing weight and the chosen common
chart are preserved.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The complete original weighted offset decays exponentially for
every actual nonlinear tube in the retained finite splice family. -/
theorem exists_trineHeight_family_uniform_nonlinearTube_offsets
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (input middle output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D middle output) (v : Strip D input middle)
      (T : StripProductTransport (trineSpatialIndexedMap u.map))
      (S : StripProductTransport (trineSpatialIndexedMap v.map))
      (δ : ℝ), 0 ≤ δ →
      ∀ (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
      (ψ : Chart), middle.val chordStart ∈ ψ.source → ψ (middle.val chordStart) = 0 →
      ∀ (B : Bool → Submodule ℝ Fibre) (eL eR : Fibre ≃L[ℝ] Fibre)
      (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
      (A : TrineGluingWholeCoefficientData L R ψ eL eR N)
      (r : ℝ) (W : Set PairFeatures) (rChart : ℝ),
      0 < r → IsOpen W →
      ContDiffOn ℝ ∞ (compactChordSplice
        (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR)
        (W ×ˢ ball 0 r) →
      (∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
        (trineSpatialFeatures u.map T (chordFinish,t),trineSpatialFeatures v.map S (chordStart,t),β) ∈ W) →
      (∀ q ∈ W, (fiberDerivative (compactChordSplice
        (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR) (q,0)).IsInvertible) →
      (∀ᶠ ℓ : ℝ in atTop,
        Nonempty (TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ)) →
      ∃ K > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
        ∀ _C : TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ,
        ∃ e : StripLp (E := Fibre) 4,
          (e : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ*|z.1|) •
            trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
              (trineSpatialGluingWholeBackground u v T S L.background R.background ℓ z,0)) ∧
          ‖e‖ ≤ K*Real.exp (-(κ*ℓ)) := by
  obtain ⟨κ,hκ,hError⟩ := exists_trineHeight_family_uniform_fixedChart_weightedResidual ε hε hπ
  refine ⟨κ,hκ,fun D hH hRound input middle output u v T S δ hδ L R ψ hx hzero
    B eL eR N A r W rChart hr hW hΦ hEnd hInv hTubes ↦ ?_⟩
  have hRead : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
      chordSplicedFibreJacobian D (hω).isNondegenerate ψ L.tube R.tube eL eR ℓ z =
        fiberDerivative (compactChordSplice (trineGluingChordReadout u.map D ψ)
          (trineGluingChordReadout v.map D ψ) eL eR)
          ((trineSpatialFeatures u.map T (stripParameter (z.1+ℓ),chordParameter z.2),
            trineSpatialFeatures v.map S (stripParameter (z.1-ℓ),chordParameter z.2),
              TauCeti.Floer.pregluingCutoff z.1),0) := by
    filter_upwards [hTubes] with ℓ hℓ z hz hs
    obtain ⟨C⟩ := hℓ
    simpa only [spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using
      (C.frame_literal z hz hs).1
  obtain ⟨M₀,M₁,M₂,M₃,hM₀,_,_,_,hFrames⟩ :=
    exists_trineSpatial_uniform_gluingFrame_bounds D u v T S L.tube R.tube ψ eL eR
      L.background R.background L.background_jet R.background_jet hr hW hΦ hEnd hInv hRead
  obtain ⟨K₀,hK₀,hResidual⟩ := hError D hH hRound input middle output u v ψ hx hzero δ hδ
  refine ⟨(M₀+1)*K₀,mul_pos (by positivity) hK₀,?_⟩
  filter_upwards [hFrames,hResidual,eventually_ge_atTop (4 : ℝ)] with ℓ hFramesℓ hResidualℓ hLong
  intro C
  obtain ⟨e,he,hNorm⟩ := hResidualℓ
  have hBound (z : Point) (hz : z ∈ chordPreglueWindow) :
      ‖(chordSplicedFibreJacobian D (hω).isNondegenerate ψ L.tube R.tube eL eR ℓ z).inverse‖ ≤ M₀ := by
    have hp : z ∈ spatialSpliceFramePatch ℓ 1 := by
      change |z.1| < 7*ℓ/16
      have hs : |z.1| ≤ 1 := abs_le.mpr hz.1
      linarith only [hLong,hs]
    exact (hFramesℓ.2.2 1 z ⟨hp,hz.2⟩).1
  obtain ⟨e',he',hNorm'⟩ := TrineGluingNonlinearTubeData.exists_restoredOffset
    L R ψ B eL eR N A C hLong hW hΦ hM₀ hBound e he
  refine ⟨e',he',?_⟩
  calc
    ‖e'‖ ≤ M₀*‖e‖ := hNorm'
    _ ≤ M₀*(K₀*Real.exp (-(κ*ℓ))) := mul_le_mul_of_nonneg_left hNorm hM₀
    _ ≤ (M₀+1)*(K₀*Real.exp (-(κ*ℓ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK₀.le (Real.exp_nonneg _))
    _ = ((M₀+1)*K₀)*Real.exp (-(κ*ℓ)) := by ring

end JainFirst.Pairwise.TrineAmbient
