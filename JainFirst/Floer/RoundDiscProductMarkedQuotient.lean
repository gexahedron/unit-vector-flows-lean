module

public import JainFirst.Floer.RoundDiscProductConstantClass
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.Floer.RoundDiscProductConstantClass
import all JainFirst.Floer.Disc
import all JainFirst.J0SplitDiscs
import all JainFirst.NativeInterface.V2.DiscEndpoints
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The actual marked moduli quotient with a constant split factor

The mark and its source reparametrization stay unchanged. Zero class in the
second factor forces it to be constant by its own geometric theorem. The
full product class, not only its projections, is the inclusion class.
The topology is the original compact-open map-and-mark quotient topology.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000

variable {E F H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {L : Set M} {K : Set N}
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure J N)
  (a₀ : K) (β : DiscClass L)

local notation "AB" => (discProductStructure A B)
local notation "Β" => (roundDiscProductConstantClass a₀ β)
local notation "U" => (MarkedDisc A 1 β)
local notation "V" => (MarkedDisc AB 1 Β)
local notation "𝒰" => (DiscModuli A 1 β)
local notation "𝒱" => (DiscModuli AB 1 Β)

/-- The actual moving marked factor, with its exact relative class. -/
def roundDiscMarkedConstantFst (v : V) : U where
  map := (holomorphicDiscProductEquiv A B v.map).1
  class_eq := by
    change v.map.val.fst.relClass = β
    rw [Disc.relClass_fst, v.class_eq]
    exact (roundDiscProductConstantClass_projections a₀ β).1
  mark := v.mark

/-- The constant factor is read at the literal marked boundary point. -/
def roundDiscMarkedConstantPoint (v : V) : K :=
  v.map.val.snd.eval (v.mark 0)

/-- Constancy in the zero-class factor identifies its entire original closed map
with the value read from the actual mark. -/
theorem roundDiscMarkedConstantPoint_eq
    (hzero : ∀ v : HolomorphicDisc J K B, v.val.relClass = 0 → ¬ v.val.Nonconstant)
    (v : V) (z : ℂ) (hz : z ∈ closedDisc) :
    (v.map.val z).2 = (roundDiscMarkedConstantPoint A B a₀ β v).val := by
  have hC : (holomorphicDiscProductEquiv A B v.map).2.val.relClass = 0 := by
    change v.map.val.snd.relClass = 0
    rw [Disc.relClass_snd, v.class_eq]
    exact (roundDiscProductConstantClass_projections a₀ β).2
  by_contra hn
  exact hzero _ hC ⟨⟨z, hz⟩, ⟨v.mark 0, sphere_subset_closedBall (v.mark 0).property⟩, hn⟩

variable [PathConnectedSpace K]

/-- Pair the moving marked disc with the literal geometric constant disc. -/
def roundDiscMarkedConstantProduct (u : U) (a : K) : V where
  map := (holomorphicDiscProductEquiv A B).symm (u.map, roundDiscConstantHolomorphic B a)
  class_eq := by
    change (u.map.val.prod (roundDiscConstant (J := J) a)).relClass = Β
    rw [roundDisc_relClass_prod_constant, u.class_eq]
    exact roundDiscProductConstantClass_eq_of_path (PathConnectedSpace.somePath a a₀) β
  mark := u.mark

omit [PathConnectedSpace K] in
private theorem roundDiscMarkedConstantFst_continuous :
    Continuous (roundDiscMarkedConstantFst A B a₀ β) := by
  have h : Continuous (fun v : V ↦ (v.map.val.closedMap, v.mark.toFun)) := continuous_induced_dom
  apply continuous_induced_rng.2
  exact ((ContinuousMap.continuous_postcomp (ContinuousMap.fst : C(M × N, M))).comp h.fst).prodMk h.snd

omit [PathConnectedSpace K] in
private theorem roundDiscMarkedConstantPoint_continuous :
    Continuous (roundDiscMarkedConstantPoint A B a₀ β) := by
  have h : Continuous (fun v : V ↦ (v.map.val.closedMap, v.mark.toFun)) := continuous_induced_dom
  let w : discBoundary → closedDisc := fun z ↦ ⟨z, sphere_subset_closedBall z.property⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  have h' : Continuous (fun v : V ↦ (v.map.val (v.mark 0)).2) :=
    continuous_snd.comp (continuous_eval.comp (h.fst.prodMk (hw.comp ((continuous_apply 0).comp h.snd))))
  exact h'.subtype_mk (fun v ↦ (v.map.val.boundary (v.mark 0).property).2)

private theorem roundDiscMarkedConstantProduct_continuous :
    Continuous (fun ua : U × K ↦ roundDiscMarkedConstantProduct A B a₀ β ua.1 ua.2) := by
  have h : Continuous (fun u : U ↦ (u.map.val.closedMap, u.mark.toFun)) := continuous_induced_dom
  have hc : Continuous (fun a : K ↦ ContinuousMap.const (closedDisc : Type) a.val) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_subtype_val.comp continuous_fst)
  apply continuous_induced_rng.2
  exact (ContinuousMap.continuous_prodMk.comp ((h.fst.comp continuous_fst).prodMk (hc.comp continuous_snd))).prodMk
    (h.snd.comp continuous_fst)

/-- Read the two actual marked quotient coordinates. -/
def roundDiscMarkedConstantRead : 𝒱 → 𝒰 × K :=
  Quotient.lift (fun v : V ↦ ((Quotient.mk _ (roundDiscMarkedConstantFst A B a₀ β v) : 𝒰),
    roundDiscMarkedConstantPoint A B a₀ β v)) (by
    intro v w hv
    obtain ⟨f, h, hm⟩ := hv
    apply Prod.ext
    · exact Quotient.sound ⟨f, fun z hz ↦ congrArg Prod.fst (h hz), hm⟩
    · exact Subtype.ext (congrArg Prod.snd ((h (sphere_subset_closedBall (v.mark 0).property)).trans
        (congrArg w.map.val (hm 0)))))

/-- Write a moving quotient and a constant point as their actual product class. -/
def roundDiscMarkedConstantWrite (qa : 𝒰 × K) : 𝒱 :=
  Quotient.liftOn qa.1 (fun u : U ↦ Quotient.mk _ (roundDiscMarkedConstantProduct A B a₀ β u qa.2)) (by
    intro u v huv
    obtain ⟨f, h, hm⟩ := huv
    exact Quotient.sound ⟨f, fun z hz ↦ Prod.ext (h hz) rfl, hm⟩)

/-- The genuine marked product conformal quotient is the moving quotient
and a point of the constant brane, in their actual topologies. -/
def roundDiscMarkedConstantHomeomorph [LocallyCompactSpace K]
    (hzero : ∀ v : HolomorphicDisc J K B, v.val.relClass = 0 → ¬ v.val.Nonconstant) :
    𝒱 ≃ₜ (𝒰 × K) where
  toFun := roundDiscMarkedConstantRead A B a₀ β
  invFun := roundDiscMarkedConstantWrite A B a₀ β
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h v =>
      exact Quotient.sound (s := MarkedDisc.reparametrization AB 1 Β)
        ⟨DiscAutomorphism.refl, fun z hz ↦ Prod.ext rfl
        (roundDiscMarkedConstantPoint_eq A B a₀ β hzero v z hz).symm, fun _ ↦ rfl⟩
  right_inv qa := by
    obtain ⟨q, a⟩ := qa
    induction q using Quotient.inductionOn with
    | h u =>
      exact Prod.ext (Quotient.sound (s := MarkedDisc.reparametrization A 1 β)
        ⟨DiscAutomorphism.refl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩)
        (Subtype.ext rfl)
  continuous_toFun := by
    apply Continuous.quotient_lift
    exact (continuous_quotient_mk'.comp (roundDiscMarkedConstantFst_continuous A B a₀ β)).prodMk
      (roundDiscMarkedConstantPoint_continuous A B a₀ β)
  continuous_invFun := by
    refine (isQuotientMap_quotient_mk' (s := MarkedDisc.reparametrization A 1 β)).continuous_lift_prod_left ?_
    exact continuous_quotient_mk'.comp (roundDiscMarkedConstantProduct_continuous A B a₀ β)

/-- The inverse on a represented point preserves the actual ordered mark
and writes the literal product representative. -/
@[simp] theorem roundDiscMarkedConstantHomeomorph_symm_apply [LocallyCompactSpace K]
    (hzero : ∀ v : HolomorphicDisc J K B, v.val.relClass = 0 → ¬ v.val.Nonconstant)
    (u : U) (a : K) :
    (roundDiscMarkedConstantHomeomorph A B a₀ β hzero).symm (Quotient.mk _ u, a) =
      Quotient.mk _ (roundDiscMarkedConstantProduct A B a₀ β u a) := rfl

end JainFirst.NativeInterface.V2
