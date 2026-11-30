module

public import JainFirst.DiagonalLocalIndex
public import JainFirst.DiscMaslovOrientation
public import JainFirst.TrineHolomorphicDisc
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Holomorphic discs with equator boundary

The two hemisphere coordinates are the relative intersection numbers with zero and infinity.
Fixing the first entry of the sphere diagonal gives both point-intersection calculations,
with the signs determined by the complex orientation of the parameter disc.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold
open OnePoint (infty)

namespace JainFirst

local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- The Riemann sphere's equator in the affine coordinate. -/
def sphereEquator : Set (OnePoint ℂ) := Set.range fun w : Circle ↦ ((w : ℂ) : OnePoint ℂ)

/-- The Riemann sphere relative to its equator. -/
abbrev equatorSpherePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (OnePoint ℂ)) sphereEquator

/-- The point in the interior of a hemisphere. The inner hemisphere is indexed by
`false`, and the outer hemisphere by `true`. -/
def hemispherePole : Bool → OnePoint ℂ
  | false => ((0 : ℂ) : OnePoint ℂ)
  | true => infty

/-- The holomorphic coordinate putting a hemisphere's pole at the origin. -/
def hemisphereChart : Bool → OpenPartialHomeomorph (OnePoint ℂ) ℂ
  | false => OnePoint.affineChart
  | true => OnePoint.invChart

/-- The chart is defined away from the opposite pole. -/
@[simp] theorem hemisphereChart_source (b : Bool) :
    (hemisphereChart b).source = {hemispherePole (!b)}ᶜ := by
  cases b <;> simp [hemisphereChart, hemispherePole]

/-- Both hemisphere charts have target the entire complex plane. -/
@[simp] theorem hemisphereChart_target (b : Bool) : (hemisphereChart b).target = univ := by
  cases b <;> simp [hemisphereChart]

/-- The chart reads its pole as zero. -/
@[simp] theorem hemisphereChart_pole (b : Bool) : hemisphereChart b (hemispherePole b) = 0 := by
  cases b <;> simp [hemisphereChart, hemispherePole]

/-- The inverse chart maps zero to its pole. -/
@[simp] theorem hemisphereChart_symm_zero (b : Bool) :
    (hemisphereChart b).symm 0 = hemispherePole b := by
  cases b <;> simp [hemisphereChart, hemispherePole]

/-- The preferred chart at a pole is the coordinate of its hemisphere. -/
theorem chartAt_hemispherePole (b : Bool) : chartAt ℂ (hemispherePole b) = hemisphereChart b := by
  cases b <;> simp [hemispherePole, hemisphereChart]

/-- Neither pole is on the equator. -/
theorem hemispherePole_notMem_equator (b : Bool) : hemispherePole b ∉ sphereEquator := by
  rintro ⟨w, hw⟩
  cases b
  · exact Circle.coe_ne_zero w (OnePoint.coe_injective hw)
  · exact OnePoint.coe_ne_infty _ hw

/-- The inverse hemisphere chart is a holomorphic map on the whole coordinate plane. -/
theorem mdifferentiable_hemisphereChart_symm (b : Bool) :
    MDifferentiable Iℂ Iℂ (hemisphereChart b).symm := by
  cases b
  · have h : ((hemisphereChart false).symm : ℂ → OnePoint ℂ) =
        fun w : ℂ ↦ (w : OnePoint ℂ) := funext OnePoint.affineChart_symm_apply
    rw [h]
    exact (OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp)
  · exact (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).mdifferentiable (by simp)

/-- Points of the equator read as unit complex numbers in either hemisphere coordinate. -/
theorem norm_hemisphereChart_eq_one (b : Bool) {w : OnePoint ℂ} (hw : w ∈ sphereEquator) :
    ‖hemisphereChart b w‖ = 1 := by
  obtain ⟨v, rfl⟩ := hw
  cases b <;> simp [hemisphereChart]

/-- A unit complex number, mapped back to the sphere in either hemisphere chart, lies on
the equator. -/
theorem hemisphereChart_symm_mem_equator (b : Bool) {w : ℂ} (hw : ‖w‖ = 1) :
    (hemisphereChart b).symm w ∈ sphereEquator := by
  let v : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  cases b
  · exact ⟨v, (OnePoint.affineChart_symm_apply w).symm⟩
  · exact ⟨v⁻¹, (OnePoint.invChart_symm_of_ne_zero (Circle.coe_ne_zero v)).symm⟩

/-- Reading an inverse chart recovers its coordinate. -/
@[simp] theorem hemisphereChart_apply_symm (b : Bool) (w : ℂ) :
    hemisphereChart b ((hemisphereChart b).symm w) = w :=
  (hemisphereChart b).right_inv (by simp)

/-- The inverse chart takes its values outside the opposite pole. -/
theorem hemisphereChart_symm_ne_opposite (b : Bool) (w : ℂ) :
    (hemisphereChart b).symm w ≠ hemispherePole (!b) := by
  have h : (hemisphereChart b).symm w ∈ (hemisphereChart b).source :=
    (hemisphereChart b).map_target (by simp)
  simpa only [hemisphereChart_source, mem_compl_iff, mem_singleton_iff] using h

/-- The pair map that intersects a Riemann sphere with the chosen pole, by fixing the
first component of the sphere diagonal. -/
def hemisphereDiagonalMap (b : Bool) : equatorSpherePair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (B := sphereEquator) (B' := offDiagonal) (TopCat.ofHom
    (roundSpherePair (ContinuousMap.const _ (hemispherePole b))
      (ContinuousMap.id (OnePoint ℂ)))) fun w hw he ↦ by
    change OnePoint.homeomorphSphere (hemispherePole b) = OnePoint.homeomorphSphere w at he
    apply hemispherePole_notMem_equator b
    rwa [OnePoint.homeomorphSphere.injective he]

/-- The complex-oriented hemisphere degree of a relative sphere class. -/
def hemisphereDegree (b : Bool) : equatorSpherePair.singularHomology ℤₘ 2 ⟶ ℤₘ :=
  TopPair.singularHomologyMap (hemisphereDiagonalMap b) ℤₘ 2 ≫ diagonalRelativeDegree

/-- A sphere-valued disc holomorphic on the open unit disc and continuous on the closed
disc, with boundary on the equator. -/
structure EquatorDisc where
  /-- The sphere-valued map. Only its restriction to the closed disc enters the conditions. -/
  toFun : ℂ → OnePoint ℂ
  /-- Continuity up to the boundary. -/
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  /-- Holomorphicity on the open unit disc. -/
  holomorphic : MDifferentiableOn Iℂ Iℂ toFun (ball 0 1)
  /-- The equator boundary condition. -/
  boundary : ∀ z ∈ sphere (0 : ℂ) 1, toFun z ∈ sphereEquator

namespace EquatorDisc

instance : CoeFun EquatorDisc (fun _ ↦ ℂ → OnePoint ℂ) := ⟨toFun⟩

/-- A complex-valued holomorphic disc with unit-modulus boundary, put in either hemisphere
chart. -/
def ofChart (b : Bool) (f : ℂ → ℂ) (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) :
    EquatorDisc where
  toFun := (hemisphereChart b).symm ∘ f
  continuousOn := (mdifferentiable_hemisphereChart_symm b).continuous.comp_continuousOn hc
  holomorphic := fun z hz ↦ (mdifferentiable_hemisphereChart_symm b).mdifferentiableAt
    |>.comp_mdifferentiableWithinAt z (hd z hz).mdifferentiableWithinAt
  boundary := fun z hz ↦ hemisphereChart_symm_mem_equator b (hb z hz)

/-- The constant disc over an equator point. -/
def const (w : Circle) : EquatorDisc where
  toFun := fun _ ↦ ((w : ℂ) : OnePoint ℂ)
  continuousOn := continuousOn_const
  holomorphic := mdifferentiableOn_const
  boundary := fun _ _ ↦ ⟨w, rfl⟩

/-- The hemisphere parametrized in its holomorphic chart by multiplication by a unit number. -/
def standard (b : Bool) (w : Circle) : EquatorDisc :=
  ofChart b (fun z ↦ (w : ℂ) * z) (continuous_const.mul continuous_id).continuousOn
    (by fun_prop)
    (fun z hz ↦ by rw [norm_mul, Circle.norm_coe, one_mul, mem_sphere_zero_iff_norm.1 hz])

/-- The explicit hemisphere disc in its defining chart. -/
@[simp] theorem standard_apply (b : Bool) (w : Circle) (z : ℂ) :
    standard b w z = (hemisphereChart b).symm ((w : ℂ) * z) := rfl

/-- The map of pairs given by the disc, using the coordinates `1, I` on its domain. -/
def pairMap (u : EquatorDisc) : diskBoundaryPair.{0} 2 ⟶ equatorSpherePair := by
  let f : C(TopCat.disk.{0} 2, OnePoint ℂ) :=
    ⟨fun z ↦ u (diskComplexParameter z),
      u.continuousOn.comp_continuous diskComplexParameter.continuous
        TrineHolomorphicDisc.diskComplexParameter_mem⟩
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : g w ∈ sphereEquator :=
    u.boundary _ (mem_sphere_zero_iff_norm.2 (norm_diskComplexParameter_boundary w))
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The ambient map underlying the relative class is the original disc. -/
@[simp] theorem pairMap_fst_apply (u : EquatorDisc) (z : TopCat.disk.{0} 2) :
    TopPair.Hom.fst u.pairMap z = u (diskComplexParameter z) := rfl

/-- The relative homology class of a disc, using the positive complex orientation. -/
def relClass (u : EquatorDisc) : ↥(equatorSpherePair.singularHomology ℤₘ 2) :=
  TopPair.singularHomologyMap u.pairMap ℤₘ 2 complexOrientedDiskClass

/-- The points of the open disc mapping to the indicated pole. -/
def polePoints (u : EquatorDisc) (b : Bool) : Set ℂ :=
  {z ∈ ball 0 1 | u z = hemispherePole b}

private theorem isClosed_polePoints (u : EquatorDisc) (b : Bool) :
    IsClosed (u.polePoints b) := by
  have he : u.polePoints b = {z ∈ closedBall (0 : ℂ) 1 | u z = hemispherePole b} := by
    ext z
    refine ⟨fun hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩, fun hz ↦ ⟨?_, hz.2⟩⟩
    apply mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne ?_)
    intro h
    exact hemispherePole_notMem_equator b (hz.2 ▸ u.boundary z (mem_sphere_zero_iff_norm.2 h))
  rw [he]
  exact isClosed_closedBall.isClosed_eq u.continuousOn continuousOn_const

/-- A chart expression of a disc is analytic at each point mapping into the chart. -/
theorem analyticAt_chart (u : EquatorDisc) (b : Bool) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hzu : u z ∈ (hemisphereChart b).source) :
    AnalyticAt ℂ (hemisphereChart b ∘ u) z := by
  let κ := hemisphereChart b
  have hd := (u.holomorphic z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have ha : κ ∈ atlas ℂ (OnePoint ℂ) := by
    dsimp [κ]
    rw [← chartAt_hemispherePole]
    exact chart_mem_atlas ℂ _
  apply Complex.analyticAt_iff_eventually_differentiableAt.2
  filter_upwards [isOpen_ball.mem_nhds hz,
    hd.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds hzu)] with w hw hw'
  exact ((mdifferentiableAt_atlas ha hw').comp w
    ((u.holomorphic w hw).mdifferentiableAt (isOpen_ball.mem_nhds hw))).differentiableAt

/-- At a point of the fibre over a pole, the chart vanishes locally precisely on that fibre. -/
theorem eventually_chart_eq_zero_iff (u : EquatorDisc) (b : Bool)
    {z : ℂ} (hz : z ∈ u.polePoints b) :
    ∀ᶠ w in 𝓝 z, hemisphereChart b (u w) = 0 ↔ w ∈ u.polePoints b := by
  let κ := hemisphereChart b
  have hp : hemispherePole b ∈ κ.source := by
    dsimp [κ]
    rw [← chartAt_hemispherePole]
    exact mem_chart_source ℂ _
  have hd := (u.holomorphic z hz.1).mdifferentiableAt (isOpen_ball.mem_nhds hz.1)
  filter_upwards [isOpen_ball.mem_nhds hz.1,
    hd.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds (hz.2.symm ▸ hp))] with w hw hwu
  change κ (u w) = 0 ↔ w ∈ ball (0 : ℂ) 1 ∧ u w = hemispherePole b
  rw [and_iff_right hw, ← (show κ (hemispherePole b) = 0 from hemisphereChart_pole b)]
  exact ⟨κ.injOn hwu hp, congrArg κ⟩

/-- The preimages of each pole are isolated. -/
theorem eventually_notMem_polePoints (u : EquatorDisc) (b : Bool)
    {z : ℂ} (hz : z ∈ u.polePoints b) : ∀ᶠ w in 𝓝[≠] z, w ∉ u.polePoints b := by
  let S := u.polePoints b
  have hloc : ∀ x ∈ S, S ∈ 𝓝 x ∨ ∀ᶠ w in 𝓝[≠] x, w ∉ S := by
    intro x hx
    have hmem : u x ∈ (hemisphereChart b).source :=
      hx.2.symm ▸ (chartAt_hemispherePole b ▸ mem_chart_source ℂ (hemispherePole b))
    have he := u.eventually_chart_eq_zero_iff b hx
    rcases (u.analyticAt_chart b hx.1 hmem).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact Or.inl ((h.and he).mono fun _ hw ↦ hw.2.mp hw.1)
    · exact Or.inr ((h.and (he.filter_mono nhdsWithin_le_nhds)).mono
        fun _ hw ↦ hw.1 ∘ hw.2.mpr)
  have hclosed : IsClosed (interior S) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxS := closure_minimal interior_subset (u.isClosed_polePoints b) hx
    rcases hloc x hxS with h | h
    · exact mem_interior_iff_mem_nhds.2 h
    · rw [eventually_nhdsWithin_iff] at h
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hx _ h
      have he : w = x := by
        by_contra hne
        exact hw hne (interior_subset hw')
      exact he ▸ hw'
  have hempty : interior S = ∅ := by
    rcases isClopen_iff.1 ⟨hclosed, isOpen_interior⟩ with h | h
    · exact h
    · have h₁ : (1 : ℂ) ∈ interior S := h.symm ▸ mem_univ _
      exact False.elim (by simpa [mem_ball_zero_iff] using (interior_subset h₁ : (1 : ℂ) ∈ S).1)
  exact (hloc z hz).resolve_left fun h ↦ by
    have hz' := mem_interior_iff_mem_nhds.2 h
    rw [hempty] at hz'
    exact hz'

/-- There are finitely many points over each pole. -/
theorem finite_polePoints (u : EquatorDisc) (b : Bool) : (u.polePoints b).Finite := by
  apply ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (u.isClosed_polePoints b)
    (fun _ hz ↦ ball_subset_closedBall hz.1)).finite
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  exact inf_principal_eq_bot.2 (u.eventually_notMem_polePoints b hz)

/-- The vanishing order in the hemisphere's holomorphic coordinate. -/
def poleMultiplicity (u : EquatorDisc) (b : Bool) (z : ℂ) : ℕ :=
  analyticOrderNatAt (hemisphereChart b ∘ u) z

/-- At a preimage of a pole the order is finite. -/
theorem poleOrder_ne_top (u : EquatorDisc) (b : Bool) {z : ℂ}
    (hz : z ∈ u.polePoints b) : analyticOrderAt (hemisphereChart b ∘ u) z ≠ ⊤ := by
  rw [ne_eq, analyticOrderAt_eq_top]
  intro h
  have he : ∀ᶠ w in 𝓝[≠] z, w ∈ u.polePoints b :=
    ((h.and (u.eventually_chart_eq_zero_iff b hz)).mono
    fun _ hw ↦ hw.2.mp hw.1).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, hw, hn⟩ := (he.and (u.eventually_notMem_polePoints b hz)).exists
  exact hn hw

/-- Each preimage of a pole has positive multiplicity. -/
theorem poleMultiplicity_pos (u : EquatorDisc) (b : Bool) {z : ℂ}
    (hz : z ∈ u.polePoints b) : 0 < u.poleMultiplicity b z := by
  have hp : u z ∈ (hemisphereChart b).source :=
    hz.2.symm ▸ (chartAt_hemispherePole b ▸ mem_chart_source ℂ (hemispherePole b))
  rw [poleMultiplicity, Nat.pos_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
    not_or, analyticOrderAt_eq_zero]
  refine ⟨fun h ↦ h.elim (fun hn ↦ hn (u.analyticAt_chart b hz.1 hp)) ?_,
    u.poleOrder_ne_top b hz⟩
  exact fun h ↦ h ((u.eventually_chart_eq_zero_iff b hz).self_of_nhds.mpr hz)

private def extension (u : EquatorDisc) : C(ℂ, OnePoint ℂ) :=
  ⟨fun z ↦ u (radialRetraction 1 z), u.continuousOn.comp_continuous
    (lipschitzWith_radialRetraction zero_le_one).continuous
    (radialRetraction_mem_closedBall zero_le_one)⟩

private theorem extension_apply (u : EquatorDisc) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    u.extension z = u z :=
  congrArg u (radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hz))

private theorem extension_fibre (u : EquatorDisc) (b : Bool) :
    {z | u.extension z = hemispherePole b} = u.polePoints b := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact (congrArg (· = hemispherePole b) (u.extension_apply (ball_subset_closedBall hz))).to_iff
      |>.trans (and_iff_right hz).symm
  · have hs : radialRetraction 1 z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_radialRetraction zero_le_one,
        min_eq_right (le_of_not_gt (mt mem_ball_zero_iff.2 hz))]
    exact iff_of_false
      (fun he ↦ hemispherePole_notMem_equator b (he ▸ u.boundary _ hs)) (fun h ↦ hz h.1)

/-- Each hemisphere degree is the sum of the complex local multiplicities at its pole. -/
theorem hemisphereDegree_relClass (u : EquatorDisc) (b : Bool) :
    hemisphereDegree b u.relClass =
      ∑ z ∈ (u.finite_polePoints b).toFinset, (u.poleMultiplicity b z : ℤ) := by
  let a : C(ℂ, OnePoint ℂ) := ContinuousMap.const _ (hemispherePole b)
  let f := u.extension
  let F := u.pairMap ≫ hemisphereDiagonalMap b
  have hS : {z | a z = f z} = u.polePoints b := by
    rw [← u.extension_fibre b]
    exact Set.ext fun _ ↦ eq_comm
  have hf : {z | a z = f z}.Finite := hS ▸ u.finite_polePoints b
  have hD : {z | a z = f z} ⊆ ball (0 : ℂ) 1 := hS ▸ fun _ hz ↦ hz.1
  have hF (z : TopCat.disk.{0} 2) :
      TopPair.Hom.fst F z = roundSpherePair a f (diskComplexParameter z) := by
    dsimp only [F]
    rw [TopPair.Hom.fst_comp, hemisphereDiagonalMap]
    erw [TopPair.ofSubsetMap_fst, TopCat.comp_app, pairMap_fst_apply]
    exact congrArg (fun w ↦ (OnePoint.homeomorphSphere (hemispherePole b),
      OnePoint.homeomorphSphere w)) (u.extension_apply
        (TrineHolomorphicDisc.diskComplexParameter_mem z)).symm
  have he (z : ℂ) (hz : z ∈ u.polePoints b) :
      sphereChartDifference a f z =ᶠ[𝓝 z] hemisphereChart b ∘ u := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with w hw
    simp [sphereChartDifference, a, f, u.extension_apply (ball_subset_closedBall hw),
      chartAt_hemispherePole]
  have hA (z : ℂ) (hz : z ∈ {z | a z = f z}) :
      AnalyticAt ℂ (sphereChartDifference a f z) z := by
    rw [hS] at hz
    have hp : u z ∈ (hemisphereChart b).source :=
      hz.2.symm ▸ (chartAt_hemispherePole b ▸ mem_chart_source ℂ (hemispherePole b))
    exact (u.analyticAt_chart b hz.1 hp).congr (he z hz).symm
  have hsum := diagonalRelativeDegree_eq_neg_sum_orders F a f hF hf hD hA
  have hfin : hf.toFinset = (u.finite_polePoints b).toFinset := by
    ext z
    simp only [Finite.mem_toFinset, hS]
  have hcoord : hemisphereDegree b u.relClass =
      -diagonalRelativeDegree (TopPair.singularHomologyMap F ℤₘ 2 standardDiskClass) := by
    rw [hemisphereDegree, relClass, complexOrientedDiskClass_eq_neg_standard,
      ConcreteCategory.comp_apply, map_neg, map_neg, ← ConcreteCategory.comp_apply,
      ← TopPair.singularHomologyMap_comp]
    exact map_neg _ _
  rw [hcoord, hsum, neg_neg, hfin]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  exact congrArg Int.ofNat (analyticOrderNatAt_congr
    (he z ((u.finite_polePoints b).mem_toFinset.1 hz)))

/-- A hemisphere degree of a holomorphic disc is nonnegative. -/
theorem hemisphereDegree_nonneg (u : EquatorDisc) (b : Bool) :
    0 ≤ hemisphereDegree b u.relClass := by
  rw [u.hemisphereDegree_relClass b]
  exact Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _

/-- Vanishing of a hemisphere degree is equivalent to avoidance of its pole. -/
theorem hemisphereDegree_eq_zero_iff (u : EquatorDisc) (b : Bool) :
    hemisphereDegree b u.relClass = 0 ↔ ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ hemispherePole b := by
  rw [u.hemisphereDegree_relClass b, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Int.natCast_nonneg _)]
  constructor
  · intro h z hz he
    have hm : z ∈ u.polePoints b := ⟨mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn ↦ hemispherePole_notMem_equator b
        (he ▸ u.boundary z (mem_sphere_zero_iff_norm.2 hn))), he⟩
    exact (Nat.ne_of_gt (u.poleMultiplicity_pos b hm))
      (Int.ofNat_eq_zero.1 (h z ((u.finite_polePoints b).mem_toFinset.2 hm)))
  · intro h z hz
    have hm := (u.finite_polePoints b).mem_toFinset.1 hz
    exact (h z (ball_subset_closedBall hm.1) hm.2).elim

/-- The standard parametrization has degree one in its own hemisphere and zero in the other. -/
theorem hemisphereDegree_standard (b c : Bool) (w : Circle) :
    hemisphereDegree c (standard b w).relClass = if c = b then 1 else 0 := by
  by_cases hcb : c = b
  · subst c
    rw [ite_eq_left rfl, hemisphereDegree_relClass]
    have hs : (standard b w).polePoints b = {0} := by
      ext z
      change z ∈ ball (0 : ℂ) 1 ∧
        (hemisphereChart b).symm ((w : ℂ) * z) = hemispherePole b ↔ z = 0
      rw [← hemisphereChart_symm_zero b]
      constructor
      · intro hz
        have h := congrArg (hemisphereChart b) hz.2
        simp only [hemisphereChart_apply_symm, mul_eq_zero, Circle.coe_ne_zero w,
          false_or] at h
        exact h
      · rintro rfl
        simp
    have ht : ((standard b w).finite_polePoints b).toFinset = {0} := by
      ext z
      simp [hs]
    have hfun : hemisphereChart b ∘ standard b w = fun z ↦ (w : ℂ) * z := by
      funext z
      rw [Function.comp_apply, standard_apply, hemisphereChart_apply_symm]
    rw [ht, Finset.sum_singleton, poleMultiplicity, hfun]
    have hA : AnalyticAt ℂ (fun z ↦ (w : ℂ) * z) 0 := analyticAt_const.mul analyticAt_id
    have hd : HasDerivAt (fun z ↦ (w : ℂ) * z) (w : ℂ) 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (w : ℂ)
    have hne : deriv (fun z : ℂ ↦ (w : ℂ) * z) 0 ≠ 0 := fun h ↦
      Circle.coe_ne_zero w (hd.deriv.symm.trans h)
    rw [analyticOrderNatAt,
      hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (mul_zero _) hne]
    rfl
  · rw [ite_eq_right hcb, hemisphereDegree_eq_zero_iff]
    have hc : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact fun z _ ↦ hemisphereChart_symm_ne_opposite b ((w : ℂ) * z)

/-- Both degrees of a constant disc vanish. -/
@[simp] theorem hemisphereDegree_const (w : Circle) (b : Bool) :
    hemisphereDegree b (const w).relClass = 0 :=
  (hemisphereDegree_eq_zero_iff _ _).2 fun _ _ he ↦
    hemispherePole_notMem_equator b ⟨w, he⟩

end EquatorDisc

end JainFirst
