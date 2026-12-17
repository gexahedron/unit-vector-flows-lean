module

public import JainFirst.Floer.RoundDiscProductMarkedChart
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.RoundDiscProductMarkedQuotient
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.CliffordSmithBridge
import all JainFirst.EquatorDisc
import all JainFirst.EquatorDiscClassification
import all TauCeti.Topology.Category.TopPair
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Realizing the constant round equator factor in the native quotient

The full zero class on the round sphere transports to the actual Riemann
sphere pair. Both hemisphere degrees vanish, so the entire projected disc
is constant. This discharges the geometric premise of the native marked
product quotient for the literal equator, without assuming constancy as a
chart condition.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 145000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "S" => TiltedTorus.sphereCoordinates

/-- The single round equator used in the actual Clifford product. -/
def roundDiscSphereEquator : Set UnitSphere := {p | (p : Vec3) 2 = 0}

@[simp] theorem roundDiscSphereEquator_mem_coordinates (p : UnitSphere) :
    (S).symm p ∈ sphereEquator ↔ p ∈ roundDiscSphereEquator := by
  change roundRiemannSphere.symm p ∈ sphereEquator ↔ (p : Vec3) 2 = 0
  rw [roundRiemannSphere_symm_apply, CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero,
    OnePoint.homeomorphSphere.apply_symm_apply]

/-- Real round equator points read as the actual circle of unit complex numbers. -/
def roundDiscSphereEquatorPoint (a : Circle) : roundDiscSphereEquator :=
  ⟨(S) ((a : ℂ) : OnePoint ℂ), (roundDiscSphereEquator_mem_coordinates _).1
    (by rw [(S).symm_apply_apply]; exact ⟨a, rfl⟩)⟩

private theorem continuous_roundDiscSphereEquatorPoint : Continuous roundDiscSphereEquatorPoint :=
  ((S).continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)).subtype_mk _

private theorem surjective_roundDiscSphereEquatorPoint : Surjective roundDiscSphereEquatorPoint := by
  intro p
  obtain ⟨a, ha⟩ := (roundDiscSphereEquator_mem_coordinates p.val).2 p.property
  exact ⟨a, Subtype.ext ((congrArg (S) ha).trans ((S).apply_symm_apply p.val))⟩

instance : PathConnectedSpace roundDiscSphereEquator :=
  surjective_roundDiscSphereEquatorPoint.pathConnectedSpace continuous_roundDiscSphereEquatorPoint

instance : CompactSpace roundDiscSphereEquator :=
  ⟨by
    rw [← range_eq_univ.mpr surjective_roundDiscSphereEquatorPoint]
    exact isCompact_range continuous_roundDiscSphereEquatorPoint⟩

/-- Apply the specified oriented sphere coordinate to an actual round disc. -/
def roundDiscSphereToEquatorDisc
    (u : HolomorphicDisc (𝓡 2) roundDiscSphereEquator Jₑ) : EquatorDisc where
  toFun := (S).symm ∘ u.val
  continuousOn := (S).symm.continuous.comp_continuousOn u.val.smooth.continuousOn
  holomorphic := by
    intro z hz
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply isPseudoholomorphicAt_ofComplexManifold_iff.mp
    have hc : IsPseudoholomorphicAt Jₑ
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (S).symm (u.val z) :=
      isPseudoholomorphicAt_iff_mfderiv.2
        ⟨(S).symm.mdifferentiable (by simp) _, SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
    exact hc.comp (Floer.V4.potentialDisc_isPseudoholomorphicAt u hz)
  boundary z hz := (roundDiscSphereEquator_mem_coordinates (u.val z)).2 (u.val.boundary hz)

/-- The actual map of pairs realizing this round-coordinate conversion. -/
def roundDiscSphereEquatorPair :
    TopPair.ofSubset (X := TopCat.of UnitSphere) roundDiscSphereEquator ⟶ equatorSpherePair :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨(S).symm, (S).symm.continuous⟩)
    (fun p hp ↦ (roundDiscSphereEquator_mem_coordinates p).2 hp)

/-- The complex equator-disc class is read from the entire original round class. -/
theorem roundDiscSphereToEquatorDisc_relClass
    (u : HolomorphicDisc (𝓡 2) roundDiscSphereEquator Jₑ) :
    (roundDiscSphereToEquatorDisc u).relClass =
      TopPair.singularHomologyMap roundDiscSphereEquatorPair Zₘ 2 u.val.relClass := by
  have h : (roundDiscSphereToEquatorDisc u).pairMap = u.val.pairMap ≫ roundDiscSphereEquatorPair :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [EquatorDisc.relClass, h, TopPair.singularHomologyMap_comp]
  rfl

/-- The zero class forces the actual round equator disc to be constant. -/
theorem roundDiscSphereEquator_zeroClass_constant
    (u : HolomorphicDisc (𝓡 2) roundDiscSphereEquator Jₑ) (hu : u.val.relClass = 0) :
    ¬ u.val.Nonconstant := by
  have h : (roundDiscSphereToEquatorDisc u).relClass = 0 := by
    rw [roundDiscSphereToEquatorDisc_relClass, hu, map_zero]
  obtain ⟨a, ha⟩ := (roundDiscSphereToEquatorDisc u).exists_eqOn_const
    (by rw [h, map_zero]) (by rw [h, map_zero])
  rintro ⟨z, w, hzw⟩
  apply hzw
  apply (S).symm.injective
  exact (ha z.property).trans (ha w.property).symm

/-- The exact one-mark quotient in the product with the genuine round sphere
and its Clifford equator. There is no input constancy or quotient model. -/
def roundDiscMarkedEquatorHomeomorph {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {L : Set M} (A : SmoothAlmostComplexStructure I M) (a₀ : roundDiscSphereEquator) (β : DiscClass L) :
    DiscModuli (discProductStructure A Jₑ) 1 (roundDiscProductConstantClass a₀ β) ≃ₜ
      (DiscModuli A 1 β × roundDiscSphereEquator) :=
  roundDiscMarkedConstantHomeomorph A Jₑ a₀ β roundDiscSphereEquator_zeroClass_constant

end JainFirst.NativeInterface.V2
