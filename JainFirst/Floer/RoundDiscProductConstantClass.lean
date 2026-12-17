module

public import JainFirst.J0SplitDiscs
import all JainFirst.J0SplitDiscs
import all JainFirst.Floer.Disc
import all JainFirst.Floer.SplitProductWeights
import all TauCeti.Topology.Category.TopPair
import Mathlib.Topology.Connected.PathConnected

/-!
# The exact class of a disc with one constant product factor

The class is the pushforward by the inclusion at the constant point. Moving
that point through the brane is a homotopy of the actual pairs. In particular,
this construction does not use a relative Künneth decomposition.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {E F H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {L : Set M} {K : Set N}

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual smooth constant disc, at a stipulated point on the brane. -/
def roundDiscConstant (a : K) : Disc J K where
  toFun := fun _ ↦ a.val
  smooth := contMDiffOn_const
  boundary := fun _ _ ↦ a.property

/-- The constant disc solves the literal unperturbed equation for every structure. -/
def roundDiscConstantHolomorphic (B : SmoothAlmostComplexStructure J N) (a : K) :
    HolomorphicDisc J K B :=
  ⟨roundDiscConstant a, fun z _ ↦ by
    change mfderiv 𝓘(ℝ, ℂ) J (fun _ : ℂ ↦ a.val) z Complex.I =
      B a.val (mfderiv 𝓘(ℝ, ℂ) J (fun _ : ℂ ↦ a.val) z (1 : ℂ))
    simp [mfderiv_const]⟩

/-- The actual inclusion of pairs at a point of the second brane. -/
def roundDiscProductPairInclusion (L : Set M) (a : K) :
    TopPair.ofSubset (X := TopCat.of M) L ⟶
      TopPair.ofSubset (X := TopCat.of (M × N)) (L ×ˢ K) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x ↦ (x, a.val), continuous_id.prodMk continuous_const⟩)
    (fun _ hx ↦ ⟨hx, a.property⟩)

/-- Fixed full relative class in the product, not just its pair of projections. -/
def roundDiscProductConstantClass (a : K) (B : DiscClass L) : DiscClass (L ×ˢ K) :=
  TopPair.singularHomologyMap (roundDiscProductPairInclusion L a) Zₘ 2 B

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The true product disc has exactly the full pushed-forward relative class. -/
theorem roundDisc_relClass_prod_constant (u : Disc I L) (a : K) :
    (u.prod (roundDiscConstant (J := J) a)).relClass = roundDiscProductConstantClass a u.relClass := by
  have h : (u.prod (roundDiscConstant (J := J) a)).pairMap =
      u.pairMap ≫ roundDiscProductPairInclusion L a :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, h, TopPair.singularHomologyMap_comp]
  rfl

/-- Moving a constant value along an actual path in its boundary brane
leaves the full relative class unchanged. -/
theorem roundDiscProductConstantClass_eq_of_path {a b : K} (γ : Path a b) (B : DiscClass L) :
    roundDiscProductConstantClass a B = roundDiscProductConstantClass b B := by
  let f (c : K) : TopCat.of M ⟶ TopCat.of (M × N) :=
    TopCat.ofHom ⟨fun x ↦ (x, c.val), continuous_id.prodMk continuous_const⟩
  let h : (f a).hom.Homotopy (f b).hom :=
    { toFun := fun p ↦ (p.2, (γ p.1).val)
      continuous_toFun := continuous_snd.prodMk
        (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
      map_zero_left := fun x ↦ congrArg (fun c : K ↦ (x, c.val)) γ.source
      map_one_left := fun x ↦ congrArg (fun c : K ↦ (x, c.val)) γ.target }
  have hH (t : unitInterval) (x : M) (hx : x ∈ L) : h (t, x) ∈ L ×ˢ K :=
    ⟨hx, (γ t).property⟩
  have he := (TopPair.ofSubsetHomotopy (B := L) (B' := L ×ˢ K) h hH).congr_singularHomologyMap Zₘ 2
  exact ConcreteCategory.congr_hom he B

/-- A fixed degenerate product class projects to the prescribed full class
in the moving factor and to zero in the constant factor. -/
theorem roundDiscProductConstantClass_projections (a : K) (B : DiscClass L) :
    TopPair.singularHomologyMap (SplitProduct.pairFst L K) Zₘ 2
        (roundDiscProductConstantClass a B) = B ∧
      TopPair.singularHomologyMap (SplitProduct.pairSnd L K) Zₘ 2
        (roundDiscProductConstantClass a B) = 0 := by
  constructor
  · have h : roundDiscProductPairInclusion L a ≫ SplitProduct.pairFst L K = 𝟙 _ :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    unfold roundDiscProductConstantClass
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
      h, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  · let f := roundDiscProductPairInclusion L a ≫ SplitProduct.pairSnd L K
    let g : TopCat.of M ⟶ (TopPair.ofSubset (X := TopCat.of N) K).snd :=
      TopCat.ofHom (ContinuousMap.const _ a)
    have h : g ≫ (TopPair.ofSubset (X := TopCat.of N) K).map = TopPair.Hom.fst f :=
      TopCat.ext fun _ ↦ rfl
    unfold roundDiscProductConstantClass
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
      TopPair.singularHomologyMap_eq_zero_of_fac f Zₘ g h]
    rfl

end JainFirst.Floer
