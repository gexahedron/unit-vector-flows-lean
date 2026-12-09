module

public import JainFirst.TrineSignedIntersection
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.DiscreteSubset

/-!
# Holomorphic discs on the trine

The boundary condition uses the product of the Riemann-to-round sphere homeomorphisms. The
relative class uses the negative of the standard disk generator, as fixed by the explicit
trine disc. Each coincidence of two coordinates is an isolated zero of a holomorphic chart
difference, and the coincidences form a finite set in the open disc.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Metric Set TauCeti Topology
open scoped Manifold

namespace JainFirst

local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The product homeomorphism from the Riemann spheres to the round spheres. -/
def riemannTrineToRound : RiemannTrineProduct ≃ₜ TrineProduct :=
  OnePoint.homeomorphSphere.prodCongr
    (OnePoint.homeomorphSphere.prodCongr OnePoint.homeomorphSphere)

/-- A disc holomorphic in the product complex structure and with boundary on the trine.
Only its values on the closed unit disc enter the conditions. -/
structure TrineHolomorphicDisc where
  /-- The map to the product of Riemann spheres. -/
  toFun : ℂ → RiemannTrineProduct
  /-- Continuity up to the boundary. -/
  continuousOn : ContinuousOn toFun (closedBall 0 1)
  /-- Holomorphicity on the open disc. -/
  holomorphic :
    MDifferentiableOn Iℂ (ModelWithCorners.prod Iℂ (ModelWithCorners.prod Iℂ Iℂ))
      toFun (ball 0 1)
  /-- The boundary values belong to the round trine level. -/
  boundary : ∀ z ∈ sphere (0 : ℂ) 1,
    trineMomentCoordinates (riemannTrineToRound (toFun z)) = 0

namespace TrineHolomorphicDisc

instance : CoeFun TrineHolomorphicDisc (fun _ ↦ ℂ → RiemannTrineProduct) := ⟨toFun⟩

/-- The round-sphere coordinates of a holomorphic trine disc. -/
def round (u : TrineHolomorphicDisc) (z : ℂ) : TrineProduct :=
  riemannTrineToRound (u z)

/-- The round-sphere map is continuous on the closed disc. -/
theorem continuousOn_round (u : TrineHolomorphicDisc) : ContinuousOn u.round (closedBall 0 1) :=
  riemannTrineToRound.continuous.comp_continuousOn u.continuousOn

/-- The complex parameter of the standard disk lies in the closed unit disc. -/
theorem diskComplexParameter_mem (z : TopCat.disk.{0} 2) :
    diskComplexParameter z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, diskComplexParameter, ContinuousMap.coe_mk,
    LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  exact z.down.property

/-- The map of pairs given by the disc and its boundary, in the basis `1, I` of the domain. -/
def pairMap (u : TrineHolomorphicDisc) : diskBoundaryPair.{0} 2 ⟶ trinePair := by
  let f : C(TopCat.disk.{0} 2, TrineProduct) :=
    ⟨fun z ↦ u.round (diskComplexParameter z),
      u.continuousOn_round.comp_continuous diskComplexParameter.continuous
        diskComplexParameter_mem⟩
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : trineMomentCoordinates (g w) = 0 :=
    u.boundary _ (mem_sphere_zero_iff_norm.2 (norm_diskComplexParameter_boundary w))
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The ambient map underlying the relative class is the disc in round-sphere coordinates. -/
@[simp]
theorem pairMap_fst_apply (u : TrineHolomorphicDisc) (z : TopCat.disk.{0} 2) :
    TopPair.Hom.fst u.pairMap z = u.round (diskComplexParameter z) :=
  rfl

/-- The complex-oriented relative class. The negative sign compensates for the
sphere orientation used in the diagonal degrees. -/
def relClass (u : TrineHolomorphicDisc) : IntegralTrineRelativeSecondHomology :=
  -((singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
      TopPair.singularHomologyMap u.pairMap intCoeffs 2).hom 1

/-- The explicit trine disc as a holomorphic disc with trine boundary. -/
def explicit : TrineHolomorphicDisc where
  toFun := trineDisc
  continuousOn := mdifferentiable_trineDisc.continuous.continuousOn
  holomorphic := mdifferentiable_trineDisc.mdifferentiableOn
  boundary z hz := trineDisc_boundary z (mem_sphere_zero_iff_norm.1 hz)

/-- The complex-oriented class of the explicit disc is the first signed basis class. -/
theorem relClass_explicit : explicit.relClass = trineDiagonalBasis 0 := by
  have h : explicit.pairMap = trineDiscPairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [relClass, h, trineDiagonalBasis_eq_neg_trineDiscBasis, trineDiscBasis_apply]
  simp [trineDiscClasses, trineDiscClass]

/-- The two complex coordinates complementary to factor `i`, in cyclic order. -/
def diagonalFactors (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) :
    OnePoint ℂ × OnePoint ℂ :=
  ![(u z).2, ((u z).2.2, (u z).1), ((u z).1, (u z).2.1)] i

/-- The round diagonal projection is the pair of complementary complex coordinates
read on the round sphere. -/
theorem diagonalProjection_round (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) :
    trineDiagonalProjection i (u.round z) =
      (OnePoint.homeomorphSphere (u.diagonalFactors i z).1,
        OnePoint.homeomorphSphere (u.diagonalFactors i z).2) := by
  fin_cases i <;> rfl

private theorem holomorphic_diagonalFactors (u : TrineHolomorphicDisc) (i : Fin 3) :
    MDifferentiableOn Iℂ (ModelWithCorners.prod Iℂ Iℂ) (u.diagonalFactors i) (ball 0 1) := by
  intro z hz
  have h := u.holomorphic z hz
  fin_cases i
  · exact h.snd
  · exact h.snd.snd.prodMk h.fst
  · exact h.fst.prodMk h.snd.fst

/-- Both complementary coordinates are continuous on the closed disc. -/
theorem continuousOn_diagonalFactors (u : TrineHolomorphicDisc) (i : Fin 3) :
    ContinuousOn (u.diagonalFactors i) (closedBall 0 1) := by
  have h := u.continuousOn
  fin_cases i
  · exact h.snd
  · exact h.snd.snd.prodMk h.fst
  · exact h.fst.prodMk h.snd.fst

/-- The trine boundary avoids every diagonal. -/
theorem diagonalFactors_ne_on_boundary (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    (u.diagonalFactors i z).1 ≠ (u.diagonalFactors i z).2 := by
  have h := TopPair.mapsTo_range_map_of_hom (trineDiagonalPairMap i)
  change MapsTo _ (Set.range (trinePair.map)) offDiagonal at h
  have hm : u.round z ∈ Set.range trinePair.map := ⟨⟨u.round z, u.boundary _ hz⟩, rfl⟩
  have hf := trineDiagonalPairMap_fst i
  rw [hf] at h
  have hd : trineDiagonalProjection i (u.round z) ∈ offDiagonal := h hm
  rw [diagonalProjection_round] at hd
  exact fun e ↦ hd (congrArg OnePoint.homeomorphSphere e)

/-- The points of the open disc mapped to the diagonal complementary to factor `i`. -/
def diagonalPoints (u : TrineHolomorphicDisc) (i : Fin 3) : Set ℂ :=
  {z ∈ ball 0 1 | (u.diagonalFactors i z).1 = (u.diagonalFactors i z).2}

/-- The preferred chart at the first coordinate, applied to the second coordinate minus the
first. At an intersection this reads both factors in a common holomorphic chart. -/
def diagonalDifference (u : TrineHolomorphicDisc) (i : Fin 3) (z w : ℂ) : ℂ :=
  let κ := chartAt ℂ (u.diagonalFactors i z).1
  κ (u.diagonalFactors i w).2 - κ (u.diagonalFactors i w).1

/-- The chart difference is analytic at every intersection. -/
theorem analyticAt_diagonalDifference (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    AnalyticAt ℂ (u.diagonalDifference i z) z := by
  let p := u.diagonalFactors i z
  let κ := chartAt ℂ p.1
  have h := (u.holomorphic_diagonalFactors i z hz.1).mdifferentiableAt
    (isOpen_ball.mem_nhds hz.1)
  have h₁ : p.1 ∈ κ.source := mem_chart_source ℂ _
  have h₂ : p.2 ∈ κ.source := hz.2 ▸ h₁
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (u.diagonalDifference i z) w := by
    filter_upwards [isOpen_ball.mem_nhds hz.1,
      h.fst.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds h₁),
      h.snd.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds h₂)] with w hw hw₁ hw₂
    have hw' := (u.holomorphic_diagonalFactors i w hw).mdifferentiableAt
      (isOpen_ball.mem_nhds hw)
    have hc {y : OnePoint ℂ} (hy : y ∈ κ.source) :
        MDifferentiableAt Iℂ Iℂ (κ : OnePoint ℂ → ℂ) y :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ p.1) hy
    exact ((hc hw₂).comp w hw'.snd).differentiableAt.sub
      ((hc hw₁).comp w hw'.fst).differentiableAt
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 hdiff

/-- Locally at an intersection, equality of the two coordinates is equivalent to the
vanishing of the common chart difference. -/
theorem eventually_diagonalDifference_eq_zero_iff (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    ∀ᶠ w in 𝓝 z, u.diagonalDifference i z w = 0 ↔ w ∈ u.diagonalPoints i := by
  let κ := chartAt ℂ (u.diagonalFactors i z).1
  have h := (u.holomorphic_diagonalFactors i z hz.1).mdifferentiableAt
    (isOpen_ball.mem_nhds hz.1)
  have h₁ : (u.diagonalFactors i z).1 ∈ κ.source := mem_chart_source ℂ _
  have h₂ : (u.diagonalFactors i z).2 ∈ κ.source := hz.2 ▸ h₁
  filter_upwards [isOpen_ball.mem_nhds hz.1,
    h.fst.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds h₁),
    h.snd.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds h₂)] with w hw hw₁ hw₂
  change κ (u.diagonalFactors i w).2 - κ (u.diagonalFactors i w).1 = 0 ↔
    w ∈ ball (0 : ℂ) 1 ∧ (u.diagonalFactors i w).1 = (u.diagonalFactors i w).2
  rw [sub_eq_zero, and_iff_right hw, eq_comm]
  exact ⟨κ.injOn hw₁ hw₂, congrArg κ⟩

private theorem isClosed_diagonalPoints (u : TrineHolomorphicDisc) (i : Fin 3) :
    IsClosed (u.diagonalPoints i) := by
  have he : u.diagonalPoints i =
      {z ∈ closedBall (0 : ℂ) 1 | (u.diagonalFactors i z).1 = (u.diagonalFactors i z).2} := by
    ext z
    refine ⟨fun hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩, fun hz ↦ ⟨?_, hz.2⟩⟩
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne
      (fun h ↦ u.diagonalFactors_ne_on_boundary i (mem_sphere_zero_iff_norm.2 h) hz.2))
  rw [he]
  exact isClosed_closedBall.isClosed_eq (u.continuousOn_diagonalFactors i).fst
    (u.continuousOn_diagonalFactors i).snd

/-- Each intersection is isolated. A nonempty interior of the coincidence set would
be closed by the local identity theorem and would therefore fill the connected plane. -/
theorem eventually_notMem_diagonalPoints (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ u.diagonalPoints i := by
  let S := u.diagonalPoints i
  have hloc : ∀ x ∈ S, S ∈ 𝓝 x ∨ ∀ᶠ w in 𝓝[≠] x, w ∉ S := by
    intro x hx
    have he := u.eventually_diagonalDifference_eq_zero_iff i hx
    rcases (u.analyticAt_diagonalDifference i hx).eventually_eq_zero_or_eventually_ne_zero with
      h | h
    · exact Or.inl ((h.and he).mono fun w hw ↦ hw.2.mp hw.1)
    · exact Or.inr ((h.and (he.filter_mono nhdsWithin_le_nhds)).mono
        fun w hw ↦ hw.1 ∘ hw.2.mpr)
  have hclosed : IsClosed (interior S) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxS := (closure_minimal interior_subset (u.isClosed_diagonalPoints i)) hx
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
      exact False.elim (by
        simpa [mem_ball_zero_iff] using (interior_subset h₁ : (1 : ℂ) ∈ S).1)
  exact (hloc z hz).resolve_left fun h ↦ by
    have hz' := mem_interior_iff_mem_nhds.2 h
    rw [hempty] at hz'
    exact hz'

/-- The disc has finitely many intersections with each diagonal. -/
theorem finite_diagonalPoints (u : TrineHolomorphicDisc) (i : Fin 3) :
    (u.diagonalPoints i).Finite := by
  apply ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (u.isClosed_diagonalPoints i)
    (fun _ hz ↦ ball_subset_closedBall hz.1)).finite
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  exact inf_principal_eq_bot.2 (u.eventually_notMem_diagonalPoints i hz)

/-- The local intersection multiplicity is the analytic order of the common chart difference. -/
def diagonalMultiplicity (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) : ℕ :=
  analyticOrderNatAt (u.diagonalDifference i z) z

end TrineHolomorphicDisc

end JainFirst
