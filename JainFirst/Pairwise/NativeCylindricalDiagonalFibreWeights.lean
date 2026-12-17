module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreActual
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Floer.Cards.PolygonMapDisc
import all JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore

/-!
# Common labelled weights on the actual cylindrical diagonal fibres

The fixed-fibre inclusion pushes the original signed native strip class to
the class of the actually inserted strip. This descends to the original
translation quotient. Restricting one common ambient labelled evaluation
therefore gives identical weights on corresponding isolated strips. Its
restriction to every end disc is the pulled-back brane character and its
absolute restriction is the pulled-back ambient background, both proved by
homology naturality. The finite weighted count equality uses the
constructed isolated-strip homeomorphism, with no supplied weight identity.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem polygonMap_absolute {ι κ : Type} {X Y : TopCat.{0}}
    (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    PolygonClass.absolute L ≫ PolygonClass.map L A f label hf =
      homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ) 2 ≫
        PolygonClass.absolute A := by
  have h : inr (labelledInclusion X L) ≫ PolygonClass.mapComplex L A f label hf =
      SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ ≫ inr (labelledInclusion Y A) := by
    unfold PolygonClass.mapComplex
    exact inr_mapArrowHom _ _ _ _
  unfold PolygonClass.absolute PolygonClass.map
  rw [Category.assoc, ← homologyι_naturality, ← Category.assoc,
    ← homologyMap_comp, h, homologyMap_comp, Category.assoc]

section LabelledClasses

variable {N : Type} [TopologicalSpace N]
  {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (x : ℝ)
  (P' : Set (Pair × N)) (rest : Set N)

/-- The literal continuous inclusion of a full compact end into its fixed
planar fibre in the original edge-first ambient manifold. -/
def fibreInclusion (σ : ℝ → ℝ) (x : ℝ) :
    TopCat.of (Pair × N) ⟶ TopCat.of (CobordismFixedBoundaryAmbient N) :=
  TopCat.ofHom ⟨fun p ↦ ((cobordismFixedPlanarParam σ x, p.1), p.2),
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩

local notation "L" => stripLabels P' (compactUpper hR rest (cobordismFixedPlanarParam σ x))
local notation "K" => stripLabels (cobordismFixedBoundaryLower σ P')
  (cobordismFixedBoundaryUpper hR rest)

/-- The original two labels are preserved separately by the actual fibre
inclusion, including their distinction when their supports intersect. -/
theorem fibreInclusion_labels : ∀ i : Bool,
    MapsTo (fibreInclusion (N := N) σ x) (L i) (K i) := by
  intro i
  cases i
  · intro p hp
    exact ⟨⟨x, rfl⟩, hp⟩
  · intro p hp
    exact hp

/-- Push actual labelled integral classes along the same fixed-fibre inclusion. -/
def fibreClassMap :
    PolygonClass (TopCat.of (Pair × N)) L ⟶
      PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient N)) K :=
  PolygonClass.map (X := TopCat.of (Pair × N))
    (Y := TopCat.of (CobordismFixedBoundaryAmbient N)) L K (fibreInclusion σ x) id (fibreInclusion_labels hR σ x P' rest)

/-- Restrict one chosen common ambient labelled evaluation. This retains
the same endpoint normalization used by the original cylindrical problem. -/
def restrictedEvaluation {Z : Type} [AddCommGroup Z] [Module ℤ Z]
    (e : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient N)) K →ₗ[ℤ] Z) :
    PolygonClass (TopCat.of (Pair × N)) L →ₗ[ℤ] Z :=
  e.comp (fibreClassMap hR σ x P' rest).hom

/-- Restriction of the common evaluation extends precisely the ambient
background pulled back to the full compact end, on every absolute class. -/
theorem restrictedEvaluation_absolute {Z : ModuleCat.{0} ℤ}
    {χ : CohomologyTwo Z (TopCat.of (CobordismFixedBoundaryAmbient N))}
    (β : ∀ i : Bool, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (K i)) Z χ)
    (z : (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (Pair × N))) Zₘ).homology 2) :
    restrictedEvaluation (Z := ↥Z) hR σ x P' rest (PolygonClass.evaluate (ι := Bool) (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (M := Z) (χ := χ) K β)
        (PolygonClass.absolute (X := TopCat.of (Pair × N)) L z) =
      ((TopCat.of (Pair × N)).singularKronecker ℤ 2
        (TopCat.singularCohomologyMap (fibreInclusion σ x) 2 χ)).hom z := by
  have hm := ConcreteCategory.congr_hom
    (polygonMap_absolute L K (fibreInclusion σ x) id
      (fibreInclusion_labels hR σ x P' rest)) z
  change fibreClassMap hR σ x P' rest (PolygonClass.absolute (X := TopCat.of (Pair × N)) L z) =
    PolygonClass.absolute (X := TopCat.of (CobordismFixedBoundaryAmbient N)) K
      (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (fibreInclusion σ x)) Zₘ) 2 z) at hm
  change PolygonClass.evaluate (ι := Bool) (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (M := Z) (χ := χ) K β
    (fibreClassMap hR σ x P' rest (PolygonClass.absolute (X := TopCat.of (Pair × N)) L z)) = _
  rw [hm, PolygonClass.evaluate_absolute]
  exact (ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (R := Zₘ) (M := Z)
      (fibreInclusion σ x) ℤ 2 χ) z).symm

/-- The restricted common evaluation has the exact pulled-back character
on every ordinary relative end-disc class. -/
theorem restrictedEvaluation_disc {Z : ModuleCat.{0} ℤ}
    {χ : CohomologyTwo Z (TopCat.of (CobordismFixedBoundaryAmbient N))}
    (β : ∀ i : Bool, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (K i)) Z χ)
    (i : Bool) (z : ↥((TopPair.ofSubset (X := TopCat.of (Pair × N)) (L i)).singularHomology Zₘ 2)) :
    restrictedEvaluation (Z := ↥Z) hR σ x P' rest (PolygonClass.evaluate (ι := Bool) (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (M := Z) (χ := χ) K β) (PolygonClass.disc (X := TopCat.of (Pair × N)) L i z) =
      ((β i).pullback (PolygonClass.labelPairMap (X := TopCat.of (Pair × N))
        (Y := TopCat.of (CobordismFixedBoundaryAmbient N)) L K (fibreInclusion σ x) id
        (fibreInclusion_labels hR σ x P' rest) i)).evaluate z := by
  have hm := ConcreteCategory.congr_hom (PolygonClass.map_disc (X := TopCat.of (Pair × N))
    (Y := TopCat.of (CobordismFixedBoundaryAmbient N)) L K (fibreInclusion σ x) id
    (fibreInclusion_labels hR σ x P' rest) i) z
  change fibreClassMap hR σ x P' rest (PolygonClass.disc (X := TopCat.of (Pair × N)) L i z) =
    PolygonClass.disc (X := TopCat.of (CobordismFixedBoundaryAmbient N)) K i (TopPair.singularHomologyMap
      (PolygonClass.labelPairMap (X := TopCat.of (Pair × N))
        (Y := TopCat.of (CobordismFixedBoundaryAmbient N)) L K (fibreInclusion σ x) id
        (fibreInclusion_labels hR σ x P' rest) i) Zₘ 2 z) at hm
  change PolygonClass.evaluate (ι := Bool) (X := TopCat.of (CobordismFixedBoundaryAmbient N)) (M := Z) (χ := χ) K β (fibreClassMap hR σ x P' rest (PolygonClass.disc (X := TopCat.of (Pair × N)) L i z)) = _
  rw [hm, PolygonClass.evaluate_disc]
  exact (BackgroundBrane.evaluate_pullback _ _ _).symm

end LabelledClasses

section NativeClasses

local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (x : ℝ)
  (P' : Set (Pair × N)) (rest : Set N)
  {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN)) (B : StripData (compactForm formN))
  (hA : ∀ t p, A.hamiltonian (t, p) = 0)
  (hB : ∀ t p, B.hamiltonian (t, p) = 0)
  (hJ : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism (t, compactInsertion (cobordismFixedPlanarParam σ x) p)
      ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P' (compactUpper hR rest (cobordismFixedPlanarParam σ x))}

local notation "ia" => insertChord hR σ x P' rest A B hA hB a
local notation "ib" => insertChord hR σ x P' rest A B hA hB b

/-- The actual inserted native strip carries precisely the pushforward of
the end strip's signed labelled class, including both open chord ends. -/
theorem insertStrip_polygonClass (u : Strip B a b) :
    (insertStrip hR σ x P' rest A B hA hB hJ u).polygonClass =
      fibreClassMap hR σ x P' rest u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  symm
  exact signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
    (fibreInclusion σ x) id (fibreInclusion_labels hR σ x P' rest)

variable (hc : ∀ u : Strip A (insertChord hR σ x P' rest A B hA hB a)
      (insertChord hR σ x P' rest A B hA hB b),
    ∀ p, (u.map p).1.1 = cobordismFixedPlanarParam σ x)

/-- The geometric class identity descends to the unchanged native
translation quotients under the constructed homeomorphism. -/
theorem moduliHomeomorph_polygonClass (q : StripModuli a b) :
    (moduliHomeomorph hR σ x P' rest A B hA hB hJ hc q).polygonClass =
      fibreClassMap hR σ x P' rest q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    exact insertStrip_polygonClass hR σ x P' rest A B hA hB hJ u.val

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (e : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient N))
    (stripLabels (cobordismFixedBoundaryLower σ P') (cobordismFixedBoundaryUpper hR rest)) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

/-- The native quotient weights agree under restriction of the common
labelled evaluation and the same coefficient character. -/
theorem moduliHomeomorph_weight (q : StripModuli a b) :
    (χ (Multiplicative.ofAdd (e (moduliHomeomorph hR σ x P' rest A B hA hB hJ hc q).polygonClass)) : K) =
      (χ (Multiplicative.ofAdd ((restrictedEvaluation hR σ x P' rest e) q.polygonClass)) : K) := by
  rw [moduliHomeomorph_polygonClass]
  rfl

include hJ hc in
/-- Equality of the finite weighted diagonal counts on the two actual
isolated native carriers. No count or weight comparison is assumed. -/
theorem isolated_weighted_count [Fintype (IsolatedStrip a b)] [Fintype (IsolatedStrip ia ib)] :
    (∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (e q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd ((restrictedEvaluation hR σ x P' rest e) q.val.polygonClass)) : K) := by
  let equiv := (isolatedStripHomeomorph hR σ x P' rest A B hA hB hJ hc).toEquiv
  calc
    _ = ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd (e (equiv q).val.polygonClass)) : K) :=
      (equiv.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun q _ ↦
      moduliHomeomorph_weight hR σ x P' rest A B hA hB hJ hc e χ q.val

end NativeClasses

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
