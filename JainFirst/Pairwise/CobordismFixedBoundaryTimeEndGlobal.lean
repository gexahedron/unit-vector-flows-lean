module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover

/-!
# Core and genuine nonautonomous end parametrix on one native domain

Each compact patch uses a fixed transverse reference. Each end uses its
own proven inverse and retains the actual conjugated variable coefficient.
The same finite squared partition is used in both source and target spaces.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped BigOperators ContDiff ENNReal

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis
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
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The images of a fixed ambient basis under the smooth actual projector
are already smooth spanning vectors; no choice of moving basis is needed. -/
theorem exists_cobordismFixedBoundary_spanning_of_traceProjections
    (P : Planes) (Proj : Bool → ℝ → Endo) (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hRange : ∀ b s, (Proj b s).range = P b s) :
    ∃ (ι : Type) (_ : Fintype ι) (q : Bool → ℝ → ι → V),
      (∀ b i, ContDiff ℝ ∞ (fun s ↦ q b s i)) ∧ ∀ b s, Submodule.span ℝ (range (q b s)) = P b s := by
  let k := finrank ℝ V
  let a := Module.finBasis ℝ V
  let q (b : Bool) (s : ℝ) (i : Fin k) := Proj b s (a i)
  refine ⟨Fin k, inferInstance, q, fun b i ↦ (hProj b).clm_apply contDiff_const, fun b s ↦ ?_⟩
  let A := (Proj b s).toLinearMap
  change Submodule.span ℝ (range (A ∘ a)) = P b s
  rw [range_comp, Submodule.span_image, a.span_eq, Submodule.map_top]
  exact hRange b s

/-- With the genuine two end frames already built, a common-compatible
actual principal and the smooth literal trace projectors yield Fredholmness
on the complete native strip at the same chosen weight. -/
theorem cobordismFixedBoundary_timeEnd_isFredholm_of_frames
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (form : SymplecticForm V) (Lagr : Submodule ℝ V) (hLagr : form.IsLagrangian Lagr)
    (P : Planes) (J : Point → AlmostComplexStructure V) (S : Point → Endo)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) closedStrip)
    (hComp : ∀ z ∈ closedStrip, form.Compatible (J z))
    (hLag : ∀ b s, form.IsLagrangian (P b s))
    (Proj : Bool → ℝ → Endo) (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hProjP : ∀ b s, (Proj b s).range = P b s)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hS : ContinuousOn S openStrip) {r : ℝ} (hr : 0 < r)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖S z‖ ≤ C * Real.exp (-r * |z.1|))
    (H : ∀ b : Bool, CobordismFixedBoundaryTimeEndFrame b δ r P (stripAlmostComplexPrincipal J))
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) :
    (stripJetOperator δ P 4 M).IsFredholm := by
  classical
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
      (stripJetOperator δ E.modelPlanes 4 E.modelSymbol).IsInvertible ∧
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
      exact ⟨E, by rw [hEP, hEM]; exact e.invertible, hE⟩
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
      have hInvE : (stripConstantPrincipal (E.model.principal 0) δ E.model.planes 4).IsInvertible :=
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
  exact (exists_cobordismFixedBoundary_timeEnd_compactParametrix δ hδ P Jp S M hM T
    (fun i ↦ (hT i).1) hSum).choose_spec.2.2

end JainFirst.Pairwise
