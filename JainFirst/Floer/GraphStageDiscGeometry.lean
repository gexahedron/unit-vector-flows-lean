module

public import JainFirst.Floer.GraphStageDiscProjection
public import JainFirst.Pairwise.NativeStageActualArea
public import JainFirst.DiscAreaClass
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Floer.GraphStageDiscProjection

/-!
# Physical area and active-factor exclusion for actual graph-stage discs

The existing native stage integration pairing is identified with the area
of each actual smooth disc. Literal one-edge projections are then used to
derive nonnegative original edge degrees and constancy of zero-degree
edge maps. At total degree one an antidiagonal edge cannot be active,
because its original degree is even. No native determinant-Maslov
calibration or completed disc chart is a premise or conclusion.
-/

public noncomputable section

open CategoryTheory Classical Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.GraphCoefficients.NativeStageSupport
open JainFirst.Pairwise.GraphCoefficients.NativeStageArea
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E]

omit [Fintype E] in
/-- On a replaced edge the original stage degree is twice the normalized
antidiagonal degree, in the full original relative class. -/
theorem graphStageDegrees_of_mem (s : Finset E) (e : E) (he : e ∈ s)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageDegrees s B e = 2 * stageDiagonalDegree s e he B := by
  classical
  change ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
    (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
    (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B) = _
  rw [dite_eq_left he, LinearMap.smul_apply, zsmul_eq_mul]
  norm_num [ModuleCat.Hom.hom]

omit [Fintype E] in
/-- On an unreplaced edge the original degree is the sum of the four
actual oriented hemisphere degrees. -/
theorem graphStageDegrees_of_notMem (s : Finset E) (e : E) (he : e ∉ s)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageDegrees s B e = stagePoleDegree s e he false false B +
      stagePoleDegree s e he false true B + stagePoleDegree s e he true false B +
      stagePoleDegree s e he true true B := by
  classical
  change ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
    (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
    (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B) = _
  rw [dite_eq_right he]
  rfl

/-- The area of the original smooth graph-stage disc is `2π` times the
sum of its original integral edge degrees. The actual support atlas and
embedded integration comparison supply this equality. -/
theorem graphStageDisc_area (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    u.area (sphereProductForm (Dart E)) =
      (2 * Real.pi) * ((∑ e : E, stageDegrees s u.relClass e : ℤ) : ℝ) := by
  let := nativeStageSupportCharts s
  let := nativeStageSupport_isManifold s
  let := nativeStageSupport_compactSpace s
  have hL : IsSmoothEmbedding (nativeStageModel s) (sphereProductModel (Dart E)) ∞
      (Subtype.val : edgeStage s → Dart E → UnitSphere) := by
    rw [← nativeStageSupportDiffeomorph_val s]
    exact isSmoothEmbedding_comp_diffeomorph (nativeStageSupportDiffeomorph s)
      (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding
  have h := DiscAreaComparison.area_eq_relativeArea hL
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero s) u
  change u.area (sphereProductForm (Dart E)) = nativeStageSupportArea s u.relClass at h
  rw [h, nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees]

/-- The area of the literal two-coordinate edge projection reads the
same original graph-edge degree. -/
theorem graphStageEdgeDisc_area (s : Finset E) (e : E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    (graphStageEdgeDisc s e u).area (sphereProductForm (Dart Unit)) =
      (2 * Real.pi) * (stageDegrees s u.relClass e : ℝ) := by
  rw [graphStageDisc_area]
  simp only [Fintype.sum_unique]
  change (2 * Real.pi) *
    (stageDegrees (graphStageSingleEdge s e) (graphStageEdgeDisc s e u).relClass () : ℝ) = _
  rw [graphStageEdgeDisc_degree]

/-- Every original edge degree of an actual round stage disc is
nonnegative; this follows from its actual projected area. -/
theorem graphStageDisc_degree_nonneg (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) (e : E) :
    0 ≤ stageDegrees s u.val.relClass e := by
  have h := (graphStageEdgeHolomorphicDisc s e u).area_nonneg
    (productStructure_compatible (Dart Unit)).tames
  change 0 ≤ (graphStageEdgeDisc s e u.val).area (sphereProductForm (Dart Unit)) at h
  rw [graphStageEdgeDisc_area] at h
  have hd : (0 : ℝ) ≤ (stageDegrees s u.val.relClass e : ℝ) :=
    nonneg_of_mul_nonneg_right h (by positivity : 0 < 2 * Real.pi)
  exact_mod_cast hd

/-- A zero original edge degree forces the whole original projected
edge disc, including both sphere coordinates, to be constant. -/
theorem graphStageEdgeDisc_not_nonconstant_of_degree_zero (s : Finset E) (e : E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hd : stageDegrees s u.val.relClass e = 0) :
    ¬ (graphStageEdgeDisc s e u.val).Nonconstant := by
  intro hnc
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos
    (graphStageEdgeHolomorphicDisc s e u) (productStructure_compatible (Dart Unit)).tames hnc
  change 0 < (graphStageEdgeDisc s e u.val).area (sphereProductForm (Dart Unit)) at hp
  rw [graphStageEdgeDisc_area, hd, Int.cast_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- The zero-degree conclusion reads back the literal original physical
sphere coordinates on the entire closed disc. -/
theorem graphStageDisc_coordinate_eq_of_degree_zero (s : Finset E) (e : E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hd : stageDegrees s u.val.relClass e = 0) (b : Bool)
    {z w : ℂ} (hz : z ∈ closedDisc) (hw : w ∈ closedDisc) :
    u.val z (e,b) = u.val w (e,b) := by
  have hc := graphStageEdgeDisc_not_nonconstant_of_degree_zero s e u hd
  have heq : graphStageEdgeDisc s e u.val z = graphStageEdgeDisc s e u.val w := by
    by_contra hn
    exact hc ⟨⟨z,hz⟩, ⟨w,hw⟩, hn⟩
  exact congrFun heq ((),b)

/-- A total-degree-one actual round stage disc has one edge of degree
one; it is unreplaced, and all other original edge degrees vanish. -/
theorem graphStageDisc_unique_active_edge (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)))
    (hs : ∑ e : E, stageDegrees s u.val.relClass e = 1) :
    ∃ e : E, e ∉ s ∧ stageDegrees s u.val.relClass e = 1 ∧
      ∀ a : E, a ≠ e → stageDegrees s u.val.relClass a = 0 := by
  classical
  let d : E → ℤ := fun e ↦ stageDegrees s u.val.relClass e
  have hn : ∀ e, 0 ≤ d e := graphStageDisc_degree_nonneg s u
  obtain ⟨e, he⟩ : ∃ e, 0 < d e := by
    by_contra! h
    have hz : ∀ e, d e = 0 := fun e ↦ le_antisymm (h e) (hn e)
    have heq : ∑ e, d e = 1 := hs
    simp only [hz, Finset.sum_const_zero] at heq
    omega
  have he1 : d e = 1 := by
    have hle := Finset.single_le_sum (f := d) (fun a _ ↦ hn a) (Finset.mem_univ e)
    have hsum : ∑ a, d a = 1 := hs
    omega
  have heN : e ∉ s := by
    intro heS
    have hEven := graphStageDegrees_of_mem s e heS u.val.relClass
    change d e = _ at hEven
    omega
  refine ⟨e, heN, he1, fun a hae ↦ ?_⟩
  have hle : ∑ k ∈ ({e,a} : Finset E), d k ≤ ∑ k, d k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ ↦ hn k)
  rw [Finset.sum_insert (by simpa using hae.symm), Finset.sum_singleton] at hle
  have hsum : ∑ k, d k = 1 := hs
  have hna := hn a
  change d a = 0
  omega

/-- Physical area exactly `2π` is equivalent to total original degree
one for every actual smooth graph-stage disc. -/
theorem graphStageDisc_area_eq_two_pi_iff (s : Finset E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    u.area (sphereProductForm (Dart E)) = 2 * Real.pi ↔
      ∑ e : E, stageDegrees s u.relClass e = 1 := by
  rw [graphStageDisc_area]
  constructor
  · intro h
    have hd : ((∑ e : E, stageDegrees s u.relClass e : ℤ) : ℝ) = 1 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hd
  · intro h
    rw [h, Int.cast_one, mul_one]

/-- A nonconstant actual round stage disc has physical area at least
`2π`, using its original integer degree and no Maslov calibration premise. -/
theorem graphStageDisc_nonconstant_area_lower_bound (s : Finset E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) (hnc : u.val.Nonconstant) :
    2 * Real.pi ≤ u.val.area (sphereProductForm (Dart E)) := by
  have hp := JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos u
    (productStructure_compatible (Dart E)).tames hnc
  rw [graphStageDisc_area] at hp ⊢
  have hpos : (0 : ℝ) < ((∑ e : E, stageDegrees s u.val.relClass e : ℤ) : ℝ) :=
    pos_of_mul_pos_right hp (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hposI : (0 : ℤ) < ∑ e : E, stageDegrees s u.val.relClass e := by exact_mod_cast hpos
  have hge : (1 : ℝ) ≤ ((∑ e : E, stageDegrees s u.val.relClass e : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ∑ e : E, stageDegrees s u.val.relClass e from by omega)
  nlinarith [Real.pi_pos]

end JainFirst.Floer.V4
