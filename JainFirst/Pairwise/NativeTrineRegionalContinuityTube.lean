module

public import JainFirst.Pairwise.TrineHeightGluingSplicedSource
public import JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompactification

/-!
# Joint continuity of the original compactified local-trine splice

The original component compactifications and the literal central splice give
joint continuity in neck length, compactified source point and displacement.
The displacement ball is the full retained `I.radius`.  Every supplied packet
has the same literal tube geometry; no continuity of its pointwise choice, no
new inverse bound and no smaller radius are hypotheses.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Input" => Square × Fibre
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

private theorem continuous_regionalTube_feature
    (f : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f)) :
    Continuous (trineSpatialResidualFeatureMap f T) :=
  (trineSpatialFeatures f T).continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Packet" ℓ:max => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius ℓ
local notation "K" => chordFlowSplicedCompactTube D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment
local notation "F" => chordFlowSplicedTube D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment
local notation "Φ" => compactChordSplice
  (trineGluingChordReadout L.representative.map D ψ)
  (trineGluingChordReadout R.representative.map D ψ)
  I.left_alignment I.right_alignment
local notation "middleFeature" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap L.representative.map L.transport)
  (trineSpatialResidualFeatureMap R.representative.map R.transport)

/-- Every supplied family of original packets has the same jointly continuous
compactified displaced tube on the full retained radius.  The parameter may be
any continuous map into the original source ray, allowing restriction of one
already selected correction family without selecting replacement packets. -/
theorem TrineHeightGluingSplicedSourceData.continuousOn_splicedCompactTube
    (S : TrineHeightGluingSplicedSourceData I)
    {A : Type*} [TopologicalSpace A]
    (length : A → Ici S.neck) (hLength : Continuous length)
    (C : ∀ a, Packet (length a : ℝ)) :
    ContinuousOn (fun p : A × Input ↦ K (length p.1 : ℝ) p.2)
      (univ ×ˢ (univ ×ˢ ball (0 : Fibre) I.radius)) := by
  let U : Set (A × Input) := univ ×ˢ (univ ×ˢ ball (0 : Fibre) I.radius)
  let a (p : A × Input) := stripEndHomeomorph.symm p.2.1.1
  let read (p : A × Input) := K (length p.1 : ℝ) p.2
  have hNeck : Continuous (fun p : A × Input ↦ (length p.1 : ℝ)) :=
    continuous_subtype_val.comp (hLength.comp continuous_fst)
  have hPosition : Continuous (fun p : A × Input ↦ p.2.1.1) :=
    continuous_snd.fst.fst
  have hTime : Continuous (fun p : A × Input ↦ p.2.1.2) :=
    continuous_snd.fst.snd
  have hTimeReal : Continuous (fun p : A × Input ↦ (p.2.1.2 : ℝ)) :=
    continuous_subtype_val.comp hTime
  have hValue : Continuous (fun p : A × Input ↦ p.2.2) :=
    continuous_snd.snd
  have ha : Continuous a := stripEndHomeomorph.symm.continuous.comp hPosition
  have hCap : I.radius ≤ 2 * I.whole_data.radius := by
    linarith [I.radius_cap, I.whole_data.radius_pos]
  have hLeft : MapsTo I.left_alignment (ball (0 : Fibre) I.radius)
      (ball 0 L.component.tube.radius) := by
    intro x hx
    exact I.whole_data.left_radius (ball_subset_ball hCap hx)
  have hRight : MapsTo I.right_alignment (ball (0 : Fibre) I.radius)
      (ball 0 R.component.tube.radius) := by
    intro x hx
    exact I.whole_data.right_radius (ball_subset_ball hCap hx)
  let g₀ (p : A × Input) : Input :=
    ((lengthShift (length p.1 : ℝ) p.2.1.1, p.2.1.2), I.left_alignment p.2.2)
  let g₁ (p : A × Input) : Input :=
    ((lengthShift (-(length p.1 : ℝ)) p.2.1.1, p.2.1.2), I.right_alignment p.2.2)
  have hg₀ : Continuous g₀ :=
    ((continuous_lengthShift.comp (hNeck.prodMk hPosition)).prodMk hTime).prodMk
      (I.left_alignment.continuous.comp hValue)
  have hg₁ : Continuous g₁ :=
    ((continuous_lengthShift.comp (hNeck.neg.prodMk hPosition)).prodMk hTime).prodMk
      (I.right_alignment.continuous.comp hValue)
  have h₀ : ContinuousOn (L.component.tube.compactTube ∘ g₀) U :=
    L.component.tube.compactTube_continuous.comp hg₀.continuousOn
      (fun p hp ↦ ⟨mem_univ _, hLeft hp.2.2⟩)
  have h₁ : ContinuousOn (R.component.tube.compactTube ∘ g₁) U :=
    R.component.tube.compactTube_continuous.comp hg₁.continuousOn
      (fun p hp ↦ ⟨mem_univ _, hRight hp.2.2⟩)
  change ContinuousOn read U
  intro q hq
  by_cases hl : a q < ((-1 : ℝ) : EReal)
  · have hNear : (L.component.tube.compactTube ∘ g₀) =ᶠ[𝓝[U] q] read := by
      filter_upwards
        [(ha.continuousAt.eventually (isOpen_Iio.mem_nhds hl)).filter_mono
          nhdsWithin_le_nhds] with p hp
      exact (chordFlowSplicedCompactTube_eq_outerLeft D hσ ψ
        L.component.tube R.component.tube I.left_alignment I.right_alignment
        (length p.1 : ℝ) p.2 hp).symm
    exact (h₀ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
  · by_cases hr : ((1 : ℝ) : EReal) < a q
    · have hNear : (R.component.tube.compactTube ∘ g₁) =ᶠ[𝓝[U] q] read := by
        filter_upwards
          [(ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hr)).filter_mono
            nhdsWithin_le_nhds] with p hp
        exact (chordFlowSplicedCompactTube_eq_outerRight D hσ ψ
          L.component.tube R.component.tube I.left_alignment I.right_alignment
          (length p.1 : ℝ) p.2 hp).symm
      exact (h₁ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
    · let V : Set (A × Input) := a ⁻¹' Ioo ((-2 : ℝ) : EReal) ((2 : ℝ) : EReal)
      have hV : IsOpen V := isOpen_Ioo.preimage ha
      have hqV : q ∈ V :=
        ⟨(EReal.coe_lt_coe_iff.mpr (by norm_num : (-2 : ℝ) < -1)).trans_le
            (le_of_not_gt hl),
          (le_of_not_gt hr).trans_lt
            (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))⟩
      have hFinite (p : A × Input) (hp : p ∈ V) : a p ≠ ⊥ ∧ a p ≠ ⊤ := by
        constructor
        · intro he
          exact (not_lt_of_ge bot_le) (he ▸ hp.1)
        · intro he
          exact (not_lt_of_ge le_top) (he ▸ hp.2)
      let z (p : A × Input) : Point := ((a p).toReal, (p.2.1.2 : ℝ))
      have hz : ContinuousOn z V :=
        (EReal.continuousOn_toReal.comp ha.continuousOn (by
          intro p hp
          simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
            using hFinite p hp)).prodMk hTimeReal.continuousOn
      have hzLong (p : A × Input) (hp : p ∈ V) : |(z p).1| ≤ (length p.1 : ℝ) / 2 := by
        have he : (((a p).toReal : ℝ) : EReal) = a p :=
          EReal.coe_toReal (hFinite p hp).2 (hFinite p hp).1
        have hlo : (-2 : ℝ) < (a p).toReal := EReal.coe_lt_coe_iff.mp (by
          simpa only [he] using hp.1)
        have hhi : (a p).toReal < (2 : ℝ) := EReal.coe_lt_coe_iff.mp (by
          simpa only [he] using hp.2)
        have hSmall : |(a p).toReal| < 2 := abs_lt.mpr ⟨hlo, hhi⟩
        have hLong : (6 : ℝ) ≤ (length p.1 : ℝ) :=
          S.neck_lower.trans (length p.1).property
        change |(a p).toReal| ≤ (length p.1 : ℝ) / 2
        linarith
      let feature (p : A × Input) := middleFeature (length p.1 : ℝ) (z p)
      have hFeature : ContinuousOn feature V := by
        have hPlus : ContinuousOn (fun p : A × Input ↦ z p + ((length p.1 : ℝ), 0)) V :=
          hz.add (hNeck.prodMk continuous_const).continuousOn
        have hMinus : ContinuousOn (fun p : A × Input ↦ z p - ((length p.1 : ℝ), 0)) V :=
          hz.sub (hNeck.prodMk continuous_const).continuousOn
        exact ((continuous_regionalTube_feature L.representative.map L.transport).comp_continuousOn
          hPlus).prodMk
          (((continuous_regionalTube_feature R.representative.map R.transport).comp_continuousOn
            hMinus).prodMk
            ((contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous.comp_continuousOn hz.fst))
      have hMiddle (p : A × Input) (hp : p ∈ U ∩ V) :
          feature p ∈ I.neighbourhood ∧
          Φ (feature p, p.2.2) ∈ ball (0 : Fibre) I.chart_radius ∧
          read p = chordFlowChartTube D ψ ((p.2.1.2 : ℝ), Φ (feature p, p.2.2)) := by
        have hzClosed : z p ∈ Floer.closedStrip := p.2.1.2.property
        have hm := (C p.1).middle (z p) hzClosed (hzLong p hp.2) p.2.2 hp.1.2.2
        have hParam : stripParameter (a p).toReal = p.2.1.1 := by
          apply stripEndHomeomorph.symm.injective
          calc
            stripEndHomeomorph.symm (stripParameter (a p).toReal) =
                (((a p).toReal : ℝ) : EReal) :=
              stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe _).symm
            _ = a p := EReal.coe_toReal (hFinite p hp.2).2 (hFinite p hp.2).1
        have ht : chordParameter (p.2.1.2 : ℝ) = p.2.1.2 :=
          projIcc_of_mem zero_le_one p.2.1.2.property
        have hPull : read p = F (length p.1 : ℝ) (z p, p.2.2) := by
          simpa only [read, z, hParam, ht] using
            chordFlowSplicedCompactTube_pullback D hσ ψ
              L.component.tube R.component.tube I.left_alignment I.right_alignment
              (length p.1 : ℝ) (z p) p.2.2
        refine ⟨hm.1, ?_, ?_⟩
        · change Φ (middleFeature (length p.1 : ℝ) (z p), p.2.2) ∈ _
          rw [hm.2.1]
          exact hm.2.2.1
        · calc
            read p = F (length p.1 : ℝ) (z p, p.2.2) := hPull
            _ = (C p.1).tube.tube (z p, p.2.2) :=
              ((C p.1).literal ⟨hzClosed, mem_univ _⟩).symm
            _ = chordFlowChartTube D ψ ((z p).2,
                chordSplicedCoordinate D hσ ψ L.component.tube R.component.tube
                  I.left_alignment I.right_alignment (length p.1 : ℝ) (z p) p.2.2) :=
              hm.2.2.2.1
            _ = chordFlowChartTube D ψ ((p.2.1.2 : ℝ), Φ (feature p, p.2.2)) := by
              rw [← hm.2.1]
      have hCoordinate : ContinuousOn (fun p : A × Input ↦ Φ (feature p, p.2.2))
          (U ∩ V) :=
        I.splice_smooth.continuousOn.comp
          ((hFeature.mono inter_subset_right).prodMk hValue.continuousOn)
          (fun p hp ↦ ⟨(hMiddle p hp).1, hp.1.2.2⟩)
      have hChart : ContinuousOn
          (fun p : A × Input ↦ chordFlowChartTube D ψ
            ((p.2.1.2 : ℝ), Φ (feature p, p.2.2))) (U ∩ V) :=
        (chordFlowChartTube_smooth D hσ ψ).continuousOn.comp
          (hTimeReal.continuousOn.prodMk hCoordinate)
          (fun p hp ↦ ⟨mem_univ _, I.chart_target
            (ball_subset_closedBall (hMiddle p hp).2.1)⟩)
      have hRead : ContinuousOn read (U ∩ V) :=
        hChart.congr (fun p hp ↦ (hMiddle p hp).2.2)
      exact (continuousWithinAt_inter (hV.mem_nhds hqV)).1 (hRead q ⟨hq, hqV⟩)

end JainFirst.Pairwise.TrineAmbient
