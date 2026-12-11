module

public import JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorNativeSpherePayloadClass
public import JainFirst.Floer.Cards.PolygonMapDisc
import all JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.RelativeEvaluationCore

/-! Include the original frozen boundary labels in common coefficient labels.

Only boundary membership changes. Every original disc/sphere map, its signed
affine readback, marked value, domain, equation and area remain the same. The
class in the common labels is the actual mapping-cone pushforward of the
original integral labelled class. No target deformation is selected. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Complex Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.PolygonClass

open HomologicalComplex HomologicalComplex.homotopyCofiber

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

/-- Absolute cycles commute with the same labelled mapping-cone map. -/
theorem map_absolute_class
    {ι κ : Type} {X Y : TopCat.{0}}
    (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    absolute L ≫ map L A f label hf =
      homologyMap (𝔐 f) 2 ≫ absolute A := by
  have hsq : inr (labelledInclusion X L) ≫ mapComplex L A f label hf =
      𝔐 f ≫ inr (labelledInclusion Y A) := by
    ext n : 1
    exact inrX_mapArrowHom_f _ _ _ _ n
  calc
    absolute L ≫ map L A f label hf =
        homologyMap (inr (labelledInclusion X L)) 2 ≫
          homologyMap (mapComplex L A f label hf) 2 ≫
            (polygonComplex Y A).homologyι 2 := by
      dsimp only [absolute,map]
      rw [Category.assoc, ← homologyι_naturality]
    _ = homologyMap
        (inr (labelledInclusion X L) ≫ mapComplex L A f label hf) 2 ≫
          (polygonComplex Y A).homologyι 2 := by
      rw [homologyMap_comp,Category.assoc]
    _ = homologyMap (𝔐 f) 2 ≫ absolute A := by
      rw [hsq,homologyMap_comp,Category.assoc]
      rfl

/-- Widening labels leaves the inserted absolute class unchanged. -/
theorem map_absolute_class_of_identity
    {ι : Type} {X : TopCat.{0}} (L A : ι → Set X)
    (h : ∀ i, L i ⊆ A i)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj X) :
    map L A (𝟙 X) id h (absolute L a) = absolute A a := by
  have H := ConcreteCategory.congr_hom
    (map_absolute_class L A (𝟙 X) id h) a
  simpa [SSet.chainComplexMap] using H

end JainFirst.PolygonClass

namespace JainFirst.Floer

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L A : Set M}

/-- The same smooth disc, viewed with a larger coefficient boundary. -/
def Disc.coefficientBoundary (h : L ⊆ A) (d : Disc I L) : Disc I A where
  toFun := d.toFun
  smooth := d.smooth
  boundary _z hz := h (d.boundary hz)

/-- Relative homology uses precisely the inclusion of the original pair. -/
theorem Disc.coefficientBoundary_relClass (h : L ⊆ A) (d : Disc I L) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) h)
      (ModuleCat.of ℤ ℤ) 2 d.relClass = (d.coefficientBoundary h).relClass := by
  have hpair : d.pairMap ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of M)) h =
      (d.coefficientBoundary h).pairMap := by
    apply TopPair.hom_ext_of_fst _
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
    exact Category.comp_id _
  unfold Disc.relClass
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp,hpair]

end JainFirst.Floer

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationLevelClass

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {p : ℝ × ℝ} {lo hi low high : Set M}

/-- The two boundary labels retain their distinct Boolean names. -/
abbrev coefficientStripLabelInclusion (hLo : lo ⊆ low) (hHi : hi ⊆ high) :
    ∀ top, stripLabels lo hi top ⊆ stripLabels low high top := by
  intro top
  cases top
  · exact hLo
  · exact hHi

/-- Widen only coefficient membership on the original frozen payload. -/
def NativeFrozenBubblePayload.coefficientLabels
    (hLo : lo ⊆ low) (hHi : hi ⊆ high) :
    NativeFrozenBubblePayload D p lo hi → NativeFrozenBubblePayload D p low high
  | .sphere s hn ha => .sphere s hn ha
  | .disc false hp d hn ha =>
      .disc false hp ⟨d.val.coefficientBoundary hLo,d.property⟩ hn ha
  | .disc true hp d hn ha =>
      .disc true hp ⟨d.val.coefficientBoundary hHi,d.property⟩ hn ha

/-- All actual geometric data of the original payload is unchanged. -/
theorem NativeFrozenBubblePayload.coefficientLabels_readback
    (hLo : lo ⊆ low) (hHi : hi ⊆ high)
    (b : NativeFrozenBubblePayload D p lo hi) :
    (b.coefficientLabels hLo hHi).affineMap = b.affineMap ∧
      (b.coefficientLabels hLo hHi).affineDomain = b.affineDomain ∧
      (b.coefficientLabels hLo hHi).attachmentValue = b.attachmentValue ∧
      (b.coefficientLabels hLo hHi).area = b.area := by
  cases b with
  | sphere s hn ha => exact ⟨rfl,rfl,rfl,rfl⟩
  | disc top hp d hn ha =>
      cases top <;> exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 16000000 in
/-- The enlarged payload contributes the pushforward of its original
integral class, including the original disc orientation and sphere class. -/
theorem NativeFrozenBubblePayload.coefficientLabels_frozenClass
    (hLo : lo ⊆ low) (hHi : hi ⊆ high)
    (b : NativeFrozenBubblePayload D p lo hi) :
    PolygonClass.map (stripLabels lo hi) (stripLabels low high)
        (𝟙 (TopCat.of M)) id (coefficientStripLabelInclusion hLo hHi)
        b.frozenLabelledClass =
      (b.coefficientLabels hLo hHi).frozenLabelledClass := by
  cases b with
  | sphere s hn ha =>
      change PolygonClass.map (stripLabels lo hi) (stripLabels low high)
        (𝟙 (TopCat.of M)) id (coefficientStripLabelInclusion hLo hHi)
        (NativeFrozenBubblePayload.sphere s hn ha).frozenLabelledClass =
          (NativeFrozenBubblePayload.sphere s hn ha).frozenLabelledClass
      rw [nativeFrozenSphereLabelledClass_eq_literal_absolute,
        nativeFrozenSphereLabelledClass_eq_literal_absolute]
      exact PolygonClass.map_absolute_class_of_identity _ _ _ _
  | disc top hp d hn ha =>
      cases top
      · have H := ConcreteCategory.congr_hom
          (PolygonClass.map_disc (stripLabels lo hi) (stripLabels low high)
            (𝟙 (TopCat.of M)) id (coefficientStripLabelInclusion hLo hHi) false)
          d.val.relClass
        change PolygonClass.map _ _ _ _ _
          (PolygonClass.disc (stripLabels lo hi) false d.val.relClass) =
            PolygonClass.disc (stripLabels low high) false
              (d.val.coefficientBoundary hLo).relClass
        exact H.trans (congrArg (PolygonClass.disc (stripLabels low high) false)
          (d.val.coefficientBoundary_relClass hLo))
      · have H := ConcreteCategory.congr_hom
          (PolygonClass.map_disc (stripLabels lo hi) (stripLabels low high)
            (𝟙 (TopCat.of M)) id (coefficientStripLabelInclusion hLo hHi) true)
          d.val.relClass
        change PolygonClass.map _ _ _ _ _
          (PolygonClass.disc (stripLabels lo hi) true d.val.relClass) =
            PolygonClass.disc (stripLabels low high) true
              (d.val.coefficientBoundary hHi).relClass
        exact H.trans (congrArg (PolygonClass.disc (stripLabels low high) true)
          (d.val.coefficientBoundary_relClass hHi))

variable {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ι → NativeBubbleRootDatum form}

/-- The coefficient class of this precise original node. The original
forest, root identity and payload remain authoritative. -/
def OriginalRescaledMatchedBubbleTrees.coefficientNodeClass
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hLo : ∀ r, (roots r).lower ⊆ low)
    (hHi : ∀ r, (roots r).upper ⊆ high) (i : Fin N) :
    PolygonClass (TopCat.of M) (stripLabels low high) :=
  ((T.forest.bubble i).coefficientLabels
    (hLo (T.forest.root i)) (hHi (T.forest.root i))).frozenLabelledClass

/-- No auxiliary class representative replaces the original node:
this is its literal labelled homology pushforward. -/
theorem OriginalRescaledMatchedBubbleTrees.coefficientNodeClass_eq_pushforward
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hLo : ∀ r, (roots r).lower ⊆ low)
    (hHi : ∀ r, (roots r).upper ⊆ high) (i : Fin N) :
    T.coefficientNodeClass hLo hHi i =
      PolygonClass.map
        (stripLabels (roots (T.forest.root i)).lower (roots (T.forest.root i)).upper)
        (stripLabels low high) (𝟙 (TopCat.of M)) id
        (coefficientStripLabelInclusion
          (hLo (T.forest.root i)) (hHi (T.forest.root i)))
        (T.frozenNodeClass i) := by
  exact ((T.forest.bubble i).coefficientLabels_frozenClass
    (hLo (T.forest.root i)) (hHi (T.forest.root i))).symm

end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.PolygonClass.map_absolute_class
#print axioms JainFirst.PolygonClass.map_absolute_class_of_identity
#print axioms JainFirst.Floer.Disc.coefficientBoundary_relClass
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.coefficientLabels_readback
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.coefficientLabels_frozenClass
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.coefficientNodeClass_eq_pushforward
