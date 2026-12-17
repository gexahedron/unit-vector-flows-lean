module

public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Exact first-order spatial backgrounds for the genuine cobordism tube

The compactified finite features are the true ambient strip centre, time
and actual frame. Their physical first derivatives, if bounded, complete
the background used by the native nonlinear Sobolev section. The
extension to the whole plane only clamps time to the actual strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open JainFirst.Analysis (boundedCompositionDomain)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)

/-- The finite genuine Cauchy–Riemann background coefficients, before
the Sobolev displacement is substituted. -/
abbrev CobordismFixedBoundarySpatialJets (E W : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  CobordismFixedBoundaryFeatures E W × (Point →L[ℝ] CobordismFixedBoundaryFeatures E W)

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- The actual closed-strip time and tangent matrix are read from the
exact compactified features. -/
def cobordismFixedBoundary_physicalFeatures
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (A : C(Square, E →L[ℝ] W)) (z : Point) : Features :=
  cobordismFixedBoundaryFeature i u A (stripParameter z.1, chordParameter z.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiffOn_cobordismFixedBoundary_physicalFeatures
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_physicalFeatures i u F.matrix) closedStrip := by
  have ht : ContDiffOn ℝ ∞ (fun w : Point ↦ (chordParameter w.2).val) closedStrip := by
    refine contDiff_snd.contDiffOn.congr fun w hw ↦ ?_
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
  have hc : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip :=
    (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  exact ht.prodMk (hc.prodMk F.matrix_smooth)

/-- Value and derivative of the actual finite coordinate family. -/
def cobordismFixedBoundary_spatialJetAt
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (A : C(Square, E →L[ℝ] W)) (z : Point) : Jets :=
  (cobordismFixedBoundary_physicalFeatures i u A z,
   fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u A) closedStrip z)

private theorem fixedBoundarySpatialBackground_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [closedStrip])
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

/-- Bounded physical derivatives produce the actual, exact background with
compact feature closure, without choosing arbitrary values on the strip. -/
theorem exists_cobordismFixedBoundary_globalSpatialBackground
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (B : ℝ) (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u F.matrix) closedStrip z‖ ≤ B) :
    ∃ b : Point →ᵇ Jets, IsCompact (closure (range b)) ∧
      (∀ z ∈ closedStrip, b z = cobordismFixedBoundary_spatialJetAt i u F.matrix z) ∧
      (∀ p ∈ closure (range b), p.1 ∈ range (cobordismFixedBoundaryFeature i u F.matrix)) := by
  let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
  let J := cobordismFixedBoundary_spatialJetAt i u F.matrix
  let cap (z : Point) : Point := (z.1, (chordParameter z.2).val)
  have hcap : Continuous cap :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hcapm (z : Point) : cap z ∈ closedStrip := (chordParameter z.2).property
  have hcap_eq {z : Point} (hz : z ∈ closedStrip) : cap z = z :=
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hs : ContDiffOn ℝ ∞ χ closedStrip := contDiffOn_cobordismFixedBoundary_physicalFeatures i u F hu
  have hJ : ContDiffOn ℝ ∞ J closedStrip := hs.prodMk
    (hs.fderivWithin (m := ∞) fixedBoundarySpatialBackground_uniqueDiff (by simp))
  let c : C(Point, Jets) := ⟨J ∘ cap, hJ.continuousOn.comp_continuous hcap hcapm⟩
  let K : Set Jets :=
    range (cobordismFixedBoundaryFeature i u F.matrix) ×ˢ closedBall (0 : Point →L[ℝ] Features) B
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace (Point →L[ℝ] Features) := FiniteDimensional.proper ℝ (Point →L[ℝ] Features)
  have hK : IsCompact K :=
    (isCompact_range (cobordismFixedBoundaryFeature i u F.matrix).continuous).prod (isCompact_closedBall _ _)
  have hcK (z : Point) : c z ∈ K := by
    refine ⟨mem_range_self (stripParameter (cap z).1, chordParameter (cap z).2), ?_⟩
    change dist (c z).2 0 ≤ B
    have hd : dist (c z).2 0 = ‖(c z).2‖ := dist_zero_right (c z).2
    exact hd.le.trans (hB (cap z) (hcapm z))
  have hdK : Continuous (fun p : Jets × Jets ↦ dist p.1 p.2) := continuous_fst.dist continuous_snd
  obtain ⟨C, hC⟩ := ((hK.prod hK).image hdK).bddAbove
  have hDist (x y : Point) : dist (c x) (c y) ≤ C :=
    hC ⟨(c x, c y), ⟨hcK x, hcK y⟩, rfl⟩
  let b : Point →ᵇ Jets := BoundedContinuousFunction.mkOfBound c C hDist
  have hClosed : closure (range b) ⊆ K :=
    closure_minimal (by rintro _ ⟨z, rfl⟩; exact hcK z) hK.isClosed
  refine ⟨b, hK.of_isClosed_subset isClosed_closure hClosed, ?_, fun _ hp ↦ (hClosed hp).1⟩
  intro z hz
  change J (cap z) = J z
  rw [hcap_eq hz]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A compact exact background satisfying the literal open domain on its
central fibre admits one common displacement radius. -/
theorem exists_cobordismFixedBoundary_spatialCoefficientRadius
    (b : Point →ᵇ Jets) (hK : IsCompact (closure (range b))) {O : Set (Jets × E)} (hO : IsOpen O)
    (hCenter : ∀ q ∈ closure (range b), (q, (0 : E)) ∈ O) :
    ∃ (U : Set Jets) (r : ℝ), IsOpen U ∧ 0 < r ∧ b ∈ boundedCompositionDomain U ∧
      U ×ˢ ball (0 : E) r ⊆ O := by
  have hs : closure (range b) ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    have hv' : v = 0 := hv
    exact hv'.symm ▸ hCenter q hq
  obtain ⟨U, V, hU, hV, hu, hv, hProd⟩ := generalized_tube_lemma hK isCompact_singleton hO hs
  have hv₀ : (0 : E) ∈ V := hv (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv₀)
  exact ⟨U, r, hU, hr, hu, fun q hq ↦ hProd ⟨hq.1, hball hq.2⟩⟩

end JainFirst.Pairwise
