module

public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactSpectral
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactNormalizedPlanes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmClosedWidth
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates

/-! The stationary model at the full middle chord uses the original spectral window and time-dependent complex structure. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


theorem stationary_coefficient (A : ℝ → Endo) (hA : ContinuousOn A Width) :
    ∃ B : Symbol, ∀ᵐ z ∂ν, ∀ q : Jet, B z q = q.2.1 + A z.2 q.2.2 := by
  let s := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let t := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let F (u : ℝ) := s + (A u).comp t
  have hc : ContinuousOn F Width :=
    continuousOn_const.add (hA.clm_comp continuousOn_const)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : ContinuousOn (fun z : Point ↦ F z.2) Floer.openStrip :=
    hc.comp continuous_snd.continuousOn fun _ hz ↦ Ioo_subset_Icc_self hz
  have hL : MemLp (fun z : Point ↦ F z.2) ∞ ν :=
    memLp_top_of_bound (hm.aestronglyMeasurable (isOpen_Ioo.preimage continuous_snd).measurableSet)
      C (Floer.openStrip_ae.mono fun z hz ↦ hC z.2 (Ioo_subset_Icc_self hz))
  refine ⟨hL.toLp _,?_⟩
  filter_upwards [hL.coeFn_toLp] with z hz q
  exact DFunLike.congr_fun hz q

theorem stationary_at_chord (hω : form.IsSymplectic) (g : HamiltonianChord P L₀ L₁)
    (lower upper : BraneData I M)
    (hl : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hl₀ : g.val (chordParameter 0) ∈ lower.support)
    (hu₁ : g.val (chordParameter 1) ∈ upper.support)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    (e : E ≃L[ℝ] TangentSpace I (g.val chordStart)) (Q₀ Q₁ : Submodule ℝ E)
    (hQ₀ : ∀ v, v ∈ Q₀ ↔ lower.TangentAt (g.val (chordParameter 0))
      (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 0 (e v)))
    (hQ₁ : ∀ v, v ∈ Q₁ ↔ upper.TangentAt (g.val (chordParameter 1))
      (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 1 (e v)))
    (A : ℝ → Endo) (hA : ContDiffOn ℝ ∞ A Width)
    (hJ : ∀ t ∈ Width, ∀ v, A t v =
      compactEndNormalizedACS P hω.isNondegenerate (g.val chordStart) e t v) :
    ∃ B : Symbol, (∀ᵐ z ∂ν, ∀ q : Jet, B z q = q.2.1 + A z.2 q.2.2) ∧
      (∀ᵐ z ∂ν, ∀ w : E, (stripSmoothWeightSpliceSymbol B δ) z (0,w,0) = w) ∧
      (stripJetOperator 0 (fun side (_ : ℝ) ↦ if side = true then Q₁ else Q₀) 4
        (stripSmoothWeightSpliceSymbol B δ)).IsInvertible := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let x := g.val chordStart
  let F (t : ℝ) : E ≃L[ℝ] TangentSpace I (g.val (chordParameter t)) :=
    e.trans ((chordFlowTangentTransport P hω.isNondegenerate x t).trans
      (tangentSpaceCast I _ _))
  let σ := (hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv
  let K := compactEndNormalizedACS P hω.isNondegenerate x e
  have h₀ : σ.IsLagrangian Q₀ :=
    (compactNormalizedPlane_of_actualTrace P hω g 0 ⟨le_rfl,zero_le_one⟩ e lower hl hl₀
      (F 0) (ContinuousLinearEquiv.refl ℝ E) Q₀ hQ₀ (fun _ ↦ rfl)).1
  have h₁ : σ.IsLagrangian Q₁ :=
    (compactNormalizedPlane_of_actualTrace P hω g 1 ⟨zero_le_one,le_rfl⟩ e upper hu hu₁
      (F 1) (ContinuousLinearEquiv.refl ℝ E) Q₁ hQ₁ (fun _ ↦ rfl)).1
  have hK : ContDiffOn ℝ ∞ (fun t ↦ (K t).toLinearMap.toContinuousLinearMap) Width :=
    hA.congr fun t ht ↦ ContinuousLinearMap.ext fun v ↦ (hJ t ht v).symm
  obtain ⟨B,hB⟩ := stationary_coefficient A hA.continuousOn
  have hd : ∀ᵐ z ∂ν, ∀ w : E, B z (0,w,0) = w := by
    filter_upwards [hB] with z hz w
    rw [hz,map_zero,add_zero]
  refine ⟨B,hB,?_,stationary_weighted_model _ B δ hd
    (RelativeIdentityRegularity.invertible_growing_of_directional_interval _ B hδ hd ?_)⟩
  · filter_upwards [stripSmoothWeightSpliceSymbol_ae B δ,hd] with z hz hs w
    rw [hz,hs,smul_zero,sub_zero]
  · intro a ha
    have hT := compactEndNormalizedACS_shiftTransverse P hω g lower upper hSpec e Q₀ Q₁
      (fun v ↦ (hQ₀ v).1) (fun v ↦ (hQ₁ v).1) (ha.trans_lt hg)
    refine signedEnd_isInvertible_of_shiftTransverse_on_closedWidth σ K
      (fun t _ ↦ compactEndNormalizedACS_compatible P hω x e t)
      (compactEndNormalizedACS_continuous P hω.isNondegenerate x e) hK h₀ h₁ hT B ?_
    filter_upwards [hB,Floer.openStrip_ae] with z hz ho q
    rw [hz,hJ z.2 (Ioo_subset_Icc_self ho)]

end JainFirst.Unconditional.CompactCompositionInverse
