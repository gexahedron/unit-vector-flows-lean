module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedGlobal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCoreModel
import all JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! On the same normalized literal continuation symbol, genuine signed
invertibility of the actual frozen time profiles gives a Fredholm segment
all the way to the original retained positive weight. The auxiliary compact
central chart uses an unweighted reference, not a second spectral cap. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 5100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


local notation "face" d => ite (d = true) chordFinish chordStart

omit [FiniteDimensional ℝ V] in
private theorem normalizedTimeEnd_defect_of_identityDecay
    (A J : Point → Endo) (z : Point) {C L r : ℝ}
    (hJ : ‖J z‖ ≤ L)
    (hA : ‖fderiv ℝ A z‖ ≤ C * Real.exp (-r * |z.1|)) :
    ‖stripFibreCRCorrection A J 0 0 z‖ ≤
      (1 + L) * C * Real.exp (-r * |z.1|) := by
  have hu : ‖((1,0) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  have hv : ‖((0,1) : Point)‖ = 1 := by norm_num [Prod.norm_def]
  let Q := fderiv ℝ A z
  have hU : ‖Q (1,0)‖ ≤ C * Real.exp (-r * |z.1|) := by
    have H := Q.le_opNorm ((1,0) : Point)
    rw [hu,mul_one] at H
    exact H.trans hA
  have hV : ‖Q (0,1)‖ ≤ C * Real.exp (-r * |z.1|) := by
    have H := Q.le_opNorm ((0,1) : Point)
    rw [hv,mul_one] at H
    exact H.trans hA
  have he : stripFibreCRCorrection A J 0 0 z = Q (1,0) + (J z).comp (Q (0,1)) := by
    simp only [stripFibreCRCorrection,Pi.zero_apply,zero_comp,comp_zero,sub_zero,zero_add,Q]
  rw [he]
  calc
    _ ≤ ‖Q (1,0)‖ + ‖J z‖ * ‖Q (0,1)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (opNorm_comp_le _ _))
    _ ≤ C * Real.exp (-r * |z.1|) + L * (C * Real.exp (-r * |z.1|)) :=
      add_le_add hU (mul_le_mul hJ hV (norm_nonneg _) ((norm_nonneg (J z)).trans hJ))
    _ = _ := by ring

/-- Keep the given compactified normalized ACS, trace projectors and
one pure coefficient while varying only the scalar analytic weight
inside the already certified signed endpoint tests. -/
theorem normalizedCompactifiedStrip_isFredholm_of_actualSignedEnds
    (σ : SymplecticForm V) (J : C(Square,AlmostComplexStructure V))
    (hComp : ∀ q, σ.Compatible (J q)) (P : Planes) (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (Proj : Bool → ℝ → Endo) (Q : Bool → Bool → Submodule ℝ V) (EndProj : Bool → Bool → Endo)
    (hP : ∀ b s, (Proj b s).range = P b s) (hQ : ∀ d b, (EndProj d b).range = Q d b)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ d b v, EndProj d b (EndProj d b v) = EndProj d b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - EndProj d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip)
    (N : Lp Symbol ∞ ν)
    (hN : ∀ᵐ z ∂ν, ∀ x : Jet, N z x = x.2.1 +
      stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) z x.2.2)
    (NEnd : Bool → Lp Symbol ∞ ν)
    (hNEnd : ∀ d, ∀ᵐ z ∂ν, ∀ x : Jet, NEnd d z x = x.2.1 +
      (J (face d,chordParameter z.2)).toLinearMap.toContinuousLinearMap x.2.2)
    {δ : ℝ} (ha : 0 ≤ δ)
    (hInv : ∀ d, (stripJetOperator 0 (fun b _ ↦ Q d b) 4
      (stripDirectionalSymbol (NEnd d) (if d then δ else -δ))).IsInvertible) :
    (stripJetOperator δ P 4 N).IsFredholm := by
  let j : C(Square,Endo) := ⟨fun q ↦ (J q).toLinearMap.toContinuousLinearMap,
    AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp J.continuous⟩
  let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
  let E (d : Bool) (z : Point) := j (face d,chordParameter z.2)
  have hJc : Continuous Jp := j.continuous.comp continuationIndexCompactifiedPoint.continuous
  have hEc (d : Bool) : Continuous (E d) :=
    j.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp continuous_snd))
  have hB : ∀ q, ‖j q‖ ≤ ‖j‖ := j.norm_coe_le_norm
  have hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖Jp z‖ ≤ L :=
    ⟨‖j‖,norm_nonneg j,fun z _ ↦ hB (continuationIndexCompactifiedPoint z)⟩
  have hEb (d : Bool) : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖E d z‖ ≤ L :=
    ⟨‖j‖,norm_nonneg j,fun z _ ↦ hB (face d,chordParameter z.2)⟩
  have hTail (d : Bool) : ∀ ε > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Ioo (0 : ℝ) 1, ‖Jp (s,t) - E d (s,t)‖ ≤ ε := by
    intro ε hε
    filter_upwards [end_uniform_of_compactSquare j d hε] with s hh t _
    exact hh t
  have hFM (d : Bool) : ∃ F : SignedContinuationTimeEndFrame d (if d then δ else -δ) r P Jp, F.potential = 0 := by
    have hNE : ∀ᵐ z ∂ν, ∀ x : Jet, NEnd d z x = x.2.1 + E d z x.2.2 + (0 : Point → Endo) z x.1 := by
      filter_upwards [hNEnd d] with z hz x
      rw [Pi.zero_apply,zero_apply,add_zero]
      change NEnd d z x = x.2.1 + (J (face d,chordParameter z.2)).toLinearMap.toContinuousLinearMap x.2.2
      exact hz x
    obtain ⟨F,_,hPot,_⟩ := exists_signedContinuationTimeEndFrame d (if d then δ else -δ) 1 hr P
      (fun b _ ↦ Q d b) Jp (E d) 0 Proj (EndProj d) hP (fun b _ ↦ hQ d b) hPi (hQi d)
      hProj (hRate d) hJc.continuousOn (hEc d).continuousOn continuousOn_const
      hJb (hEb d) (hTail d) (NEnd d) hNE (hInv d)
    exact ⟨F,hPot⟩
  choose F hPot using hFM
  have hCov (d : Bool) : ∃ C ≥ (0 : ℝ), ∀ z ∈
      ({z | (F d).depth < signedStripTailLength (!d) z} ∩ openStrip),
      ‖stripFibreCRCorrection (F d).intoModel (F d).principal 0 (F d).potential z‖ ≤ C * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F d).outOfModel Jp (F d).potential 0 z‖ ≤ C * Real.exp (-r * |z.1|) := by
    obtain ⟨B, hB₀, hNear⟩ := (F d).nearIdentity
    obtain ⟨L,hL,hFJ⟩ := (F d).principalBound
    let M := max L ‖j‖
    have hM : 0 ≤ M := hL.trans (le_max_left _ _)
    refine ⟨(1+M)*B,by positivity,fun z hz ↦ ?_⟩
    rw [hPot d]
    exact ⟨normalizedTimeEnd_defect_of_identityDecay (F d).intoModel (F d).principal z
        ((hFJ z hz.2).trans (le_max_left _ _))
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hNear z hz).1),
      normalizedTimeEnd_defect_of_identityDecay (F d).outOfModel Jp z
        ((hB (continuationIndexCompactifiedPoint z)).trans (le_max_right _ _))
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hNear z hz).2)⟩
  obtain ⟨c,hCore⟩ := exists_continuation_coreModel_of_one_actual_plane σ
    (J (continuationIndexCompactifiedPoint (0,0))) (P false 0) (hComp _) (hLag false 0)
  exact continuation_isFredholm_of_exactSignedFrames δ ha c (fun _ ↦ σ) P
    (J ∘ continuationIndexCompactifiedPoint) 0 hJs (fun z _ ↦ hComp (continuationIndexCompactifiedPoint z))
    hLag Proj hProj hP N (by simpa only [Pi.zero_apply,zero_apply,add_zero] using hN)
    hJb continuousOn_const ⟨0,le_rfl,by simp⟩ hr F hCov hCore

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedStrip_isFredholm_of_actualSignedEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedStrip_isFredholm_of_actualSignedEnds
