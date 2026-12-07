module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalEndFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreTransport

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
The actual timed stationary limiting operators give both directional end
models at the original absolute weight. Scalar shifting preserves every
actual fibre commutator and all moving boundary planes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
local notation "PlaneField" V:max => (Bool → ℝ → Submodule ℝ V)
local instance directionalParametrixFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section DirectionalParametrix

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "JetV" => (V × V × V)
local notation "SymbolV" => (JetV →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)

private def shiftPotential (a : ℝ) (S : Point → (V →L[ℝ] V)) (z : Point) : (V →L[ℝ] V) :=
  S z - a • ContinuousLinearMap.id ℝ V

omit [FiniteDimensional ℝ V] in
private theorem shiftPotential_correction (a : ℝ) (F J S T : Point → (V →L[ℝ] V)) :
    Native.StripAnalysis.stripFibreCRCorrection F J (shiftPotential a S) (shiftPotential a T) =
      Native.StripAnalysis.stripFibreCRCorrection F J S T := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  simp [Native.StripAnalysis.stripFibreCRCorrection, shiftPotential, ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ V] in
private theorem directional_symbol_exact (a : ℝ)
    (J S : Point → (V →L[ℝ] V)) (M : Lp SymbolV ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : JetV, M z q = q.2.1 + J z q.2.2 + S z q.1) :
    ∀ᵐ z ∂ν, ∀ q : JetV,
      stripDirectionalSymbol M a z q = q.2.1 + J z q.2.2 + shiftPotential a S z q.1 := by
  filter_upwards [hM, stripDirectionalSymbol_ae M a] with z hzs hLong q
  rw [hLong, hzs]
  simp only [shiftPotential, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  abel

omit [FiniteDimensional ℝ V] in
private def shiftTimeEndPatch (a : ℝ) {P : Planes} {J S : Point → (V →L[ℝ] V)}
    (F : CobordismFixedBoundaryTimeEndPatch P J S) :
    CobordismFixedBoundaryTimeEndPatch P J (shiftPotential a S) where
  modelPlanes := F.modelPlanes
  modelPrincipal := F.modelPrincipal
  modelPotential := shiftPotential a F.modelPotential
  modelSymbol := stripDirectionalSymbol F.modelSymbol a
  modelExact := directional_symbol_exact a F.modelPrincipal F.modelPotential F.modelSymbol F.modelExact
  intoModel := F.intoModel
  outOfModel := F.outOfModel
  intoPrincipal := F.intoPrincipal
  outPrincipal := F.outPrincipal
  intoBound := by rw [shiftPotential_correction]; exact F.intoBound
  outBound := by rw [shiftPotential_correction]; exact F.outBound
  intoDecay := by rw [shiftPotential_correction]; exact F.intoDecay
  outDecay := by rw [shiftPotential_correction]; exact F.outDecay

/-- Scalar shifting commutes through all retained actual patch maps. Thus
the existing timed-strip parametrix applies with exactly the same compact
defects, not a model whose central potential has been discarded. -/
theorem cylindrical_directional_isFredholm_of_timeEndPatches
    {ι : Type} [Fintype ι] (a : ℝ) (P : Planes) (J S : Point → (V →L[ℝ] V)) (M : Lp SymbolV ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : JetV, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → CobordismFixedBoundaryTimeEndPatch P J S)
    (hInv : ∀ i, (stripJetOperator 0 (F i).modelPlanes 4
      (stripDirectionalSymbol (F i).modelSymbol a)).IsInvertible)
    (hPartition : ∀ᵐ z ∂ν, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm := by
  exact (exists_cobordismFixedBoundary_timeEnd_compactParametrix 0 le_rfl P J
    (shiftPotential a S) (stripDirectionalSymbol M a) (directional_symbol_exact a J S M hM)
    (fun i ↦ shiftTimeEndPatch a (F i)) hInv hPartition).choose_spec.2.2

/-- The actual smooth trace projectors give the compact core, and the two
timed angular end frames give the far patches, for one signed shift. -/
theorem cylindrical_directional_isFredholm_of_frames
    (a : ℝ) (c : StripTransverseModel V)
    (form : SymplecticForm V) (Lagr : Submodule ℝ V) (hLagr : form.IsLagrangian Lagr)
    (P : Planes) (J : Point → AlmostComplexStructure V) (S : Point → (V →L[ℝ] V))
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hComp : ∀ z ∈ Floer.closedStrip, form.Compatible (J z))
    (hLag : ∀ b s, form.IsLagrangian (P b s))
    (Proj : Bool → ℝ → (V →L[ℝ] V)) (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hProjP : ∀ b s, (Proj b s).range = P b s)
    (M : Lp SymbolV ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : JetV, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hS : ContinuousOn S openStrip) {r : ℝ} (hr : 0 < r)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C * Real.exp (-r * |z.1|))
    (H : ∀ b : Bool, CylindricalDirectionalTimeEndFrame b a r P (stripAlmostComplexPrincipal J))
    (hCorePlus : (stripConstantPrincipal (c.principal 0) |a| c.planes 4).IsInvertible)
    (hCoreMinus : (stripConstantPrincipal (c.principal 0) (-|a|) c.planes 4).IsInvertible) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm := by
  classical
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hCoreInv : (stripJetOperator 0 c.planes 4
      (stripDirectionalSymbol (constantStripJetSymbol (c.principal 0)) a)).IsInvertible :=
    stationaryDirectionalStrip_isInvertible 4
      (fun b ↦ if b = true then c.upperPlane else c.lowerPlane) (c.principal 0) a
      (by norm_num) hCorePlus hCoreMinus
  let Jp := stripAlmostComplexPrincipal J
  have hJc : ContinuousOn Jp openStrip := hJ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  let R : ℝ := max 0 (max (H false).depth (H true).depth)
  have hR : 0 ≤ R := le_max_left _ _
  have hDR (b : Bool) : (H b).depth ≤ R := by
    cases b
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ι, hi, q, hq, hSpan⟩ := exists_cobordismFixedBoundary_spanning_of_traceProjections P Proj hProj hProjP
  have hBoundary (b : Bool) (s : ℝ) (_ : |s| ≤ R + 2) :
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, form.IsLagrangian (P b t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P b t) :=
    ⟨ι, hi, univ, isOpen_univ, mem_univ _, q b, fun i ↦ (hq b i).contDiffOn,
      fun t _ ↦ hLag b t, fun t _ ↦ hSpan b t⟩
  have hCore (z : stripCutoffCore R) : ∃ F : StripTransverseLocalFrame P Jp r,
      F.model = c ∧ z.val ∈ F.region :=
    exists_variablePrincipal_coreFrames c form Lagr hLagr P J hJ hComp R hr.le hBoundary z.val z.property
  choose G hG using hCore
  let U (z : stripCutoffCore R) := (G z).region
  have hCover : stripCutoffCore R ⊆ ⋃ j, U j := fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩, (hG ⟨z,hz⟩).2⟩
  obtain ⟨F, index, φ, hφ, hφL, hφR, hφF, hφcover, R', hL, hR'⟩ :=
    exists_compactCore_and_twoTail_strip_cutoffs R hR U (fun z ↦ (G z).regionOpen) hCover
  obtain ⟨χ, hχ, hPart, hχB, hχD⟩ := exists_normalized_strip_cutoffs_with_derivative_decay
    φ hφ hφcover (Sum.inl false) (Sum.inl true) R' r hr hL hR'
  obtain ⟨L, hL₀, hJL⟩ := hJb
  obtain ⟨Cs, hCs, hSC⟩ := hSd
  have hOne (i : Bool ⊕ F) : ∃ E : CobordismFixedBoundaryTimeEndPatch P Jp S,
      (stripJetOperator 0 E.modelPlanes 4 (stripDirectionalSymbol E.modelSymbol a)).IsInvertible ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, E.outOfModel.toFun z (E.intoModel.toFun z v) = (χ i z)^2 • v := by
    obtain ⟨K, hK, hDχ⟩ := hχD i
    cases i with
    | inl b =>
      let e := H b
      let O : Set Point := {z | e.depth < signedStripTailLength (!b) z}
      have hO : IsOpen O := isOpen_lt continuous_const (contDiff_signedStripTailLength (!b)).continuous
      have hsupp : tsupport (χ (Sum.inl b)) ⊆ O := by
        intro z hz
        have hs := (hχ (Sum.inl b)).2 hz
        have hg := hDR b
        cases b
        · have hb : z.1 < -R := hφL hs
          change (H false).depth < -z.1
          linarith
        · have hb : R < z.1 := hφR hs
          change (H true).depth < z.1
          linarith
      obtain ⟨Bi, hBi, hFBound⟩ := e.frameBound
      obtain ⟨Ci, hCi, hFDecay⟩ := e.jetBound
      obtain ⟨Li, hLi, hRefBound⟩ := e.principalBound
      let C := max Ci Cs
      have hJet (z : Point) (hz : z ∈ O ∩ openStrip) :
          ‖fderiv ℝ e.intoModel z‖ ≤ C * Real.exp (-r * |z.1|) ∧
          ‖fderiv ℝ e.outOfModel z‖ ≤ C * Real.exp (-r * |z.1|) := by
        have hle := mul_le_mul_of_nonneg_right (le_max_left Ci Cs) (Real.exp_nonneg (-r * |z.1|))
        exact ⟨(hFDecay z hz).1.trans hle, (hFDecay z hz).2.trans hle⟩
      obtain ⟨E, hEP, _, hEM, hE⟩ := exists_cobordismFixedBoundary_timeEndLocalPatch_of_cutoff
        P e.planes Jp S e.principal e.symbol e.symbolExact hJc hS e.principalContinuous hO
        (χ (Sum.inl b)) (hχ (Sum.inl b)).1 hsupp e.intoModel e.outOfModel e.intoSmooth e.outSmooth
        (fun z hz ↦ (e.inverse z hz).1) (fun z hz ↦ (e.inverse z hz).2) e.intertwines e.intoPlanes e.outPlanes
        hBi (hCi.trans (le_max_left _ _)) hK (hLi.trans (le_max_right _ _)) hr
        (fun z hz ↦ hχB (Sum.inl b) z (Ioo_subset_Icc_self hz)) hDχ hFBound hJet
        (fun z hz ↦ ⟨(hJL z hz).trans (le_max_left _ _), (hRefBound z hz).trans (le_max_right _ _)⟩)
        (fun z hz ↦ (hSC z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
      exact ⟨E, by rw [hEP, hEM]; exact e.directionalInvertible, hE⟩
    | inr j =>
      let e := G (index j.val)
      obtain ⟨Bi, hBi, hFBound⟩ := e.bounded
      obtain ⟨Ci, hCi, hFDecay⟩ := e.jetDecay
      let C := max Ci Cs
      let B := max L ‖e.model.principal 0‖
      have hJet (z : Point) (hz : z ∈ e.region ∩ openStrip) :
          ‖fderiv ℝ e.intoModel z‖ ≤ C * Real.exp (-r * |z.1|) ∧
          ‖fderiv ℝ e.outOfModel z‖ ≤ C * Real.exp (-r * |z.1|) := by
        have hle := mul_le_mul_of_nonneg_right (le_max_left Ci Cs) (Real.exp_nonneg (-r * |z.1|))
        exact ⟨(hFDecay z hz).1.trans hle, (hFDecay z hz).2.trans hle⟩
      obtain ⟨E, hEModel, hE⟩ := exists_stripTransverseModelPatch_of_cutoff e.model P Jp S hJc hS e.regionOpen
        (χ (Sum.inr j)) (hχ (Sum.inr j)).1 ((hχ (Sum.inr j)).2.trans (hφF j))
        e.intoModel e.outOfModel e.intoSmooth e.outSmooth (fun z hz ↦ (e.inverse z hz).1)
        (fun z hz ↦ (e.inverse z hz).2) e.principal e.intoPlanes e.outPlanes hBi
        (hCi.trans (le_max_left _ _)) hK (hL₀.trans (le_max_left _ _)) hr
        (fun z hz ↦ hχB (Sum.inr j) z (Ioo_subset_Icc_self hz)) hDχ hFBound hJet
        (show ∀ z ∈ openStrip, ‖Jp z‖ ≤ B ∧ ‖e.model.principal z‖ ≤ B from
          fun z hz ↦ ⟨(hJL z hz).trans (le_max_left _ _), le_max_right _ _⟩)
        (fun z hz ↦ (hSC z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
      have hModel : E.model = c := hEModel.trans (hG (index j.val)).1
      refine ⟨CobordismFixedBoundaryTimeEndPatch.ofConstant E, ?_, hE⟩
      change (stripJetOperator 0 E.model.planes 4
        (stripDirectionalSymbol (constantStripJetSymbol (E.model.principal 0)) a)).IsInvertible
      rw [hModel]
      exact hCoreInv
  choose T hT using hOne
  have hSum : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (T i).outOfModel.toFun z ((T i).intoModel.toFun z v) = v := by
    filter_upwards [Floer.openStrip_ae] with z hz
    intro v
    have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [Finset.sum_congr rfl (fun i _ ↦ (hT i).2 z hc v), ← Finset.sum_smul, hPart z hc, one_smul]
  exact cylindrical_directional_isFredholm_of_timeEndPatches a P Jp S M hM T
    (fun i ↦ (hT i).1) hSum


end DirectionalParametrix

end JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_directional_isFredholm_of_timeEndPatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_directional_isFredholm_of_timeEndPatches

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_directional_isFredholm_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_directional_isFredholm_of_frames
