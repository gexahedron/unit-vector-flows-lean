module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwiseCore
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmShiftPatch
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCovariantLocalPatch
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal
public import JainFirst.Native.StripAnalysis.LocalFrameRestriction
public import JainFirst.Native.StripAnalysis.CompactCorePatch
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! Compact core plus exact signed tails on the original growing-weight
strip. The core is treated at zero weight by an exact transport; that
transport retains both true signed shifts at infinity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Native.StripAnalysis
open ContinuousLinearMap
open Native.Slice.Block (stripCutoffCore stripConstantPrincipal exists_compactCore_and_twoTail_strip_cutoffs
  exists_normalized_strip_cutoffs_with_derivative_decay)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance continuationSignedGlobal_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- With the genuine two end frames already built, the pointwise-compatible
actual principal and the smooth literal trace projectors yield Fredholmness
on the complete native strip at the same chosen weight. -/
theorem continuation_isFredholm_of_exactSignedFrames
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (form : Point → SymplecticForm V)
    (P : Planes) (J : Point → AlmostComplexStructure V) (S : Point → Endo)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) closedStrip)
    (hComp : ∀ z ∈ closedStrip, (form z).Compatible (J z))
    (hLag : ∀ b s, (form (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (P b s))
    (Proj : Bool → ℝ → Endo) (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hProjP : ∀ b s, (Proj b s).range = P b s)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hSc : ContinuousOn S closedStrip)
    (hSb : ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C)
    {r : ℝ} (hr : 0 < r)
    (H : ∀ b : Bool, SignedContinuationTimeEndFrame b (if b then δ else -δ) r P
      (stripAlmostComplexPrincipal J))
    (hCovariant : ∀ b : Bool, ∃ C ≥ (0 : ℝ), ∀ z ∈
      ({z | (H b).depth < signedStripTailLength (!b) z} ∩ openStrip),
      ‖stripFibreCRCorrection (H b).intoModel (H b).principal S (H b).potential z‖ ≤
        C * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (H b).outOfModel (stripAlmostComplexPrincipal J) (H b).potential S z‖ ≤
        C * Real.exp (-r * |z.1|))
    (hCoreInv : (stripConstantPrincipal (c.principal 0) 0 c.planes 4).IsInvertible) :
    (stripJetOperator δ P 4 M).IsFredholm := by
  classical
  let Jp := stripAlmostComplexPrincipal J
  have hJc : ContinuousOn Jp openStrip := hJ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hS : ContinuousOn S openStrip := hSc.mono fun _ hz ↦ Ioo_subset_Icc_self hz
  let Sδ (z : Point) := subtractScalar S (fun z ↦ signedWeight δ z.1) z
  have hSδ : ContinuousOn Sδ closedStrip :=
    hSc.sub (((continuous_signedWeight δ).comp continuous_fst).smul continuous_const).continuousOn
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
          (∀ t ∈ I, (form (t, if b = true then (1 : ℝ) else 0)).IsLagrangian (P b t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P b t) :=
    ⟨ι, hi, univ, isOpen_univ, mem_univ _, q b, fun i ↦ (hq b i).contDiffOn,
      fun t _ ↦ hLag b t, fun t _ ↦ hSpan b t⟩
  have hCore (z : stripCutoffCore R) : ∃ F : StripTransverseLocalFrame P Jp r,
      F.model = c ∧ z.val ∈ F.region :=
    exists_continuation_coreFrames_of_pointwise_form c form P J hJ hComp R hr.le hBoundary z.val z.property
  have hCoreB (z : stripCutoffCore R) : ∃ F : StripTransverseLocalFrame P Jp r,
      F.model = c ∧ z.val ∈ F.region ∧ F.region ⊆ ball z.val 1 := by
    obtain ⟨F, hF, hzF⟩ := hCore z
    let B := F.region ∩ ball z.val 1
    exact ⟨F.restrict B (F.regionOpen.inter isOpen_ball) inter_subset_left, hF,
      ⟨hzF, mem_ball_self zero_lt_one⟩, inter_subset_right⟩
  choose G hG using hCoreB
  let U (z : stripCutoffCore R) := (G z).region
  have hCover : stripCutoffCore R ⊆ ⋃ j, U j := fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩, (hG ⟨z,hz⟩).2.1⟩
  obtain ⟨F, index, φ, hφ, hφL, hφR, hφF, hφcover, R', hL, hR'⟩ :=
    exists_compactCore_and_twoTail_strip_cutoffs R hR U (fun z ↦ (G z).regionOpen) hCover
  obtain ⟨χ, hχ, hPart, hχB, hχD⟩ := exists_normalized_strip_cutoffs_with_derivative_decay
    φ hφ hφcover (Sum.inl false) (Sum.inl true) R' r hr hL hR'
  obtain ⟨L, hL₀, hJL⟩ := hJb
  obtain ⟨Cs, _, hSC⟩ := hSb
  have hOne (i : Bool ⊕ F) : ∃ E : CobordismFixedBoundaryTimeEndPatch P Jp Sδ,
      (stripJetOperator 0 E.modelPlanes 4 E.modelSymbol).IsInvertible ∧
      ∀ z ∈ closedStrip, ∀ v, E.outOfModel.toFun z (E.intoModel.toFun z v) = (χ i z)^2 • v := by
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
      obtain ⟨Di, hDi, hFJet⟩ := e.jetBound
      obtain ⟨Ci, hCi, hCov⟩ := hCovariant b
      obtain ⟨Li, hLi, hRefBound⟩ := e.principalBound
      obtain ⟨E, hEP, _, _, hEM, hInto, hOut, hE⟩ := exists_covariantTimeEndLocalPatch_with_cutoffReadout
        P e.planes Jp S e.principal e.potential e.symbol e.symbolExact hJc hS e.principalContinuous e.potentialContinuous hO
        (χ (Sum.inl b)) (hχ (Sum.inl b)).1 hsupp e.intoModel e.outOfModel e.intoSmooth e.outSmooth
        (fun z hz ↦ (e.inverse z hz).1) (fun z hz ↦ (e.inverse z hz).2) e.intertwines e.intoPlanes e.outPlanes
        hBi hCi hDi hK (hLi.trans (le_max_right _ _)) hr
        (fun z hz ↦ hχB (Sum.inl b) z (Ioo_subset_Icc_self hz)) hDχ hFBound hFJet
        (fun z hz ↦ ⟨(hJL z hz).trans (le_max_left _ _), (hRefBound z hz).trans (le_max_right _ _)⟩)
        hCov
      have hShift (z : Point) (hz : z ∈ tsupport (χ (Sum.inl b))) :
          signedWeight δ z.1 = if b then δ else -δ := by
        have hEnd := hsupp hz
        cases b
        · exact signedWeight_of_nonpos δ (by
            change (H false).depth < -z.1 at hEnd
            linarith [(H false).depthOne])
        · exact signedWeight_of_one_le δ (by
            change (H true).depth < z.1 at hEnd
            linarith [(H true).depthOne])
      have hOffIn (z : Point) (hz : z ∉ tsupport (χ (Sum.inl b))) : E.intoModel.toFun z = 0 := by
        -- The cutoff patch constructor exposes the product through localization.
        rw [hInto]
        simp [image_eq_zero_of_notMem_tsupport hz]
      have hOffOut (z : Point) (hz : z ∉ tsupport (χ (Sum.inl b))) : E.outOfModel.toFun z = 0 := by
        rw [hOut]
        simp [image_eq_zero_of_notMem_tsupport hz]
      let E' := timeEndPatch_with_signedWeight E δ (if b then δ else -δ)
        (Eventually.of_forall fun z ↦ if hz : z ∈ tsupport (χ (Sum.inl b))
          then Or.inl (hShift z hz) else Or.inr (hOffIn z hz))
        (Eventually.of_forall fun z ↦ if hz : z ∈ tsupport (χ (Sum.inl b))
          then Or.inl (hShift z hz) else Or.inr (hOffOut z hz))
      refine ⟨E', ?_, hE⟩
      change (stripJetOperator 0 E.modelPlanes 4
        (stripDirectionalSymbol E.modelSymbol (if b then δ else -δ))).IsInvertible
      rw [hEP, hEM]
      exact e.invertible
    | inr j =>
      let e := G (index j.val)
      have hχc : HasCompactSupport (χ (Sum.inr j)) := by
        let z := (index j.val).val
        have hc : tsupport (χ (Sum.inr j)) ⊆ closedBall z 1 :=
          ((hχ (Sum.inr j)).2.trans (hφF j)).trans
            ((hG (index j.val)).2.2.trans ball_subset_closedBall)
        exact (isCompact_closedBall z 1).of_isClosed_subset (isClosed_tsupport (χ (Sum.inr j))) hc
      obtain ⟨E, hEModel, hE⟩ := exists_stripTransverseModelPatch_of_compactCore e.model P Jp Sδ
        hJ.continuousOn hSδ e.regionOpen (χ (Sum.inr j)) (hχ (Sum.inr j)).1 hχc
        ((hχ (Sum.inr j)).2.trans (hφF j)) e.intoModel e.outOfModel e.intoSmooth e.outSmooth
        (fun z hz ↦ (e.inverse z hz).1) (fun z hz ↦ (e.inverse z hz).2)
        e.principal e.intoPlanes e.outPlanes
      have hModel : E.model = c := hEModel.trans (hG (index j.val)).1
      have hInvE : (stripConstantPrincipal (E.model.principal 0) 0 E.model.planes 4).IsInvertible :=
        hModel.symm ▸ hCoreInv
      refine ⟨CobordismFixedBoundaryTimeEndPatch.ofConstant E, ?_, hE⟩
      rw [CobordismFixedBoundaryTimeEndPatch.ofConstant_operator]
      exact hInvE
  choose T hT using hOne
  have hSum : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (T i).outOfModel.toFun z ((T i).intoModel.toFun z v) = v := by
    filter_upwards [Floer.openStrip_ae] with z hz
    intro v
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [Finset.sum_congr rfl (fun i _ ↦ (hT i).2 z hc v), ← Finset.sum_smul, hPart z hc, one_smul]
  obtain ⟨N, hN⟩ := exists_stripCRJetCoefficient_lp Jp Sδ hJc
    (hSδ.mono fun _ hz ↦ Ioo_subset_Icc_self hz) hJL
    (C := Cs + δ) (fun z hz ↦ by
      change ‖S z - signedWeight δ z.1 • ContinuousLinearMap.id ℝ V‖ ≤ _
      have hs : ‖signedWeight δ z.1 • ContinuousLinearMap.id ℝ V‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (abs_signedWeight_le δ z.1 hδ)
      exact (norm_sub_le _ _).trans (add_le_add (hSC z hz) hs))
  have hFred := (exists_cobordismFixedBoundary_timeEnd_compactParametrix 0 le_rfl P Jp Sδ N hN T
    (fun i ↦ (hT i).1) hSum).choose_spec.2.2
  apply isFredholm_originalWeight_of_signedModel δ hδ P Jp S M N hM ?_ hFred
  filter_upwards [hN] with z hz v
  rw [hz]
  simp only [Sδ, subtractScalar, sub_apply, smul_apply, id_apply]
  abel


end JainFirst.Pairwise.NativeSelectedContinuationFredholm
