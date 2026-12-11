module

public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientClassInclusion
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalFrozenCoefficientLabels
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The outgoing-graph representative of the same frozen bubble class

Only a lower disc uses vertical graph transport. Its original relative
homology class is pushed along a map of its single lower-boundary pair.
The interpolation remains in the common lower coefficient support.
No preservation of the upper brane by that ambient shear is required.

Upper discs and spheres keep their literal original maps and classes.
The original holomorphic payload and frozen structure remain authoritative;
no deformed map is asserted to solve their equation.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalBroken.Characters Pairwise.CylindricalGraphBraneAttachment
open ContinuationMovingCoefficientLabels ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section VerticalTransport

variable {N : Type} [TopologicalSpace N]

private def verticalGraphShift (prof ref : ℝ → ℝ) (r : ℝ)
    (z : CobordismFixedBoundaryAmbient N) : CobordismFixedBoundaryAmbient N :=
  ((⟨z.1.1.re, z.1.1.im + r * (ref z.1.1.re - prof z.1.1.re)⟩, z.1.2), z.2)

private theorem continuous_verticalGraphShift
    {prof ref : ℝ → ℝ} (hprof : Continuous prof) (href : Continuous ref) :
    Continuous (fun q : ℝ × CobordismFixedBoundaryAmbient N ↦
      verticalGraphShift prof ref q.1 q.2) := by
  have hre : Continuous (fun q : ℝ × CobordismFixedBoundaryAmbient N ↦ q.2.1.1.re) :=
    Complex.continuous_re.comp continuous_snd.fst.fst
  have him : Continuous (fun q : ℝ × CobordismFixedBoundaryAmbient N ↦ q.2.1.1.im) :=
    Complex.continuous_im.comp continuous_snd.fst.fst
  change Continuous (fun q : ℝ × CobordismFixedBoundaryAmbient N ↦
    ((Complex.equivRealProdCLM.symm
      (q.2.1.1.re, q.2.1.1.im + q.1 * (ref q.2.1.1.re - prof q.2.1.1.re)),
      q.2.1.2), q.2.2))
  exact ((Complex.equivRealProdCLM.symm.continuous.comp
    (hre.prodMk (him.add (continuous_fst.mul ((href.comp hre).sub (hprof.comp hre)))))).prodMk
      continuous_snd.fst.snd).prodMk continuous_snd.snd

/-- The literal vertical shear from the supplied graph to the supplied
reference graph. All horizontal and compact coordinates are fixed. -/
def frozenGraphShear (prof ref : ℝ → ℝ)
    (hprof : Continuous prof) (href : Continuous ref) :
    C(CobordismFixedBoundaryAmbient N, CobordismFixedBoundaryAmbient N) :=
  ⟨fun z ↦ ((⟨z.1.1.re, z.1.1.im + 1 * (ref z.1.1.re - prof z.1.1.re)⟩,
      z.1.2), z.2), by
    exact (continuous_verticalGraphShift hprof href).comp
      (continuous_const.prodMk continuous_id)⟩

private theorem frozenGraphShear_graph
    (P : Set ((UnitSphere × UnitSphere) × N))
    (prof ref : ℝ → ℝ) (hprof : Continuous prof) (href : Continuous ref) :
    MapsTo (frozenGraphShear prof ref hprof href)
      (cobordismFixedBoundaryLower prof P) (cobordismFixedBoundaryLower ref P) := by
  intro z hz
  refine ⟨?_, hz.2⟩
  obtain ⟨x, hx⟩ := hz.1
  refine ⟨x, ?_⟩
  change cobordismFixedPlanarParam ref x =
    ⟨z.1.1.re, z.1.1.im + 1 * (ref z.1.1.re - prof z.1.1.re)⟩
  rw [← hx]
  simp [cobordismFixedPlanarParam]

private def frozenGraphShearHomotopy
    (prof ref : ℝ → ℝ) (hprof : Continuous prof) (href : Continuous ref) :
    (ContinuousMap.id (CobordismFixedBoundaryAmbient N)).Homotopy
      (frozenGraphShear prof ref hprof href) where
  toFun q := verticalGraphShift prof ref (q.1 : ℝ) q.2
  continuous_toFun := (continuous_verticalGraphShift hprof href).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left := by
    intro z
    simp [verticalGraphShift]
  map_one_left _ := rfl

end VerticalTransport

section ActualFrozenClass

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Support" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Track" prof:max => cobordismFixedBoundaryLower prof Support
local notation "Labels" => stripLabels Low High
local notation "GraphLabels" prof:max => stripLabels (Track prof) High

variable (prof ref : ℝ → ℝ) (hprof : Continuous prof) (href : Continuous ref)

/-- This map concerns the lower-boundary pair alone. No assertion about
the image of the unchanged upper brane is made or needed. -/
def frozenLowerGraphPairMap :
    TopPair.ofSubset (X := TopCat.of Target) (Track prof) ⟶
      TopPair.ofSubset (X := TopCat.of Target) (Track ref) :=
  TopPair.ofSubsetMap (TopCat.ofHom (frozenGraphShear prof ref hprof href))
    (by exact frozenGraphShear_graph Support prof ref hprof href)

private theorem frozenGraphShearHomotopy_coefficient
    (τ : unitInterval) (z : Target) (hz : z ∈ Track prof) :
    frozenGraphShearHomotopy prof ref hprof href (τ, z) ∈ Low := by
  have hzLow := physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof hz
  change assemble edge (z.1.2, z.2) ∈
    movingCoefficientHeightImage hRef upper hUpper a '' G.vertexConstraint at hzLow ⊢
  exact hzLow

/-- On the same original lower relative class, transport to the reference
graph followed by coefficient inclusion agrees with original inclusion.
The proof is the explicit single-pair homotopy, not an assumed class equality. -/
theorem frozenLowerGraphPairMap_coefficient_homology
    (c : DiscClass (Track prof)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
          (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a ref))
        Zₘ 2
        (TopPair.singularHomologyMap
          (frozenLowerGraphPairMap G edge hRef upper hUpper a prof ref hprof href)
          Zₘ 2 c) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
          (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof))
        Zₘ 2 c := by
  let f := frozenLowerGraphPairMap G edge hRef upper hUpper a prof ref hprof href
  let j₀ := TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
    (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof)
  let j₁ := TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
    (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a ref)
  have hComposite : f ≫ j₁ =
      TopPair.ofSubsetMap (TopCat.ofHom (frozenGraphShear prof ref hprof href))
        (fun z hz ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a ref (frozenGraphShear_graph Support prof ref hprof href hz)) := by
    dsimp only [f,j₁,frozenLowerGraphPairMap]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)
  have H : TopPair.Homotopy j₀ (f ≫ j₁) := by
    rw [hComposite]
    exact TopPair.ofSubsetHomotopy (frozenGraphShearHomotopy prof ref hprof href)
      (frozenGraphShearHomotopy_coefficient G edge hRef upper hUpper a prof ref hprof href)
  have h := H.congr_singularHomologyMap Zₘ 2
  rw [TopPair.singularHomologyMap_comp] at h
  exact (ConcreteCategory.congr_hom h c).symm

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ℝ × ℝ}

/-- An explicit reference-graph representative of the same frozen class.
The lower-disc term is the relative homology pushforward of the ORIGINAL
disc. The upper-disc and sphere terms keep their actual maps. -/
def frozenOutgoingGraphClass
    (b : NativeFrozenBubblePayload D p (Track prof) High) :
    PolygonClass (TopCat.of Target) (GraphLabels ref) :=
  match b with
  | .sphere sphere _ _ =>
      PolygonClass.absolute (X := TopCat.of Target) (GraphLabels ref)
        (ContinuousMap.singularHomologyMap ℤ 2
          (⟨sphere.val, sphere.property.1.continuous⟩ : C(OnePoint ℂ, Target))
          equatorRiemannSphereClass)
  | .disc false _ d _ _ =>
      PolygonClass.disc (X := TopCat.of Target) (GraphLabels ref) false
        (TopPair.singularHomologyMap
          (frozenLowerGraphPairMap G edge hRef upper hUpper a prof ref hprof href)
          Zₘ 2 d.val.relClass)
  | .disc true _ d _ _ =>
      PolygonClass.disc (X := TopCat.of Target) (GraphLabels ref) true d.val.relClass

/-- The explicit outgoing representative has exactly the original
coefficient node class. The lower proof uses only its single-label pair;
the upper brane is never required to be invariant under the shear. -/
theorem frozenOutgoingGraphClass_coefficient_readback
    (b : NativeFrozenBubblePayload D p (Track prof) High) :
    PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
      (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
        (by
          intro label z hz
          change z ∈ Labels label
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s ref label hz)
        (frozenOutgoingGraphClass G edge hRef upper hUpper a hR s prof ref hprof href b) =
      (b.coefficientLabels
        (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof)
        (Set.Subset.refl High)).frozenLabelledClass := by
  cases b with
  | sphere sphere hn ha =>
      change PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
        (by
          intro label z hz
          change z ∈ Labels label
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s ref label hz)
        (PolygonClass.absolute (X := TopCat.of Target) (GraphLabels ref)
          (ContinuousMap.singularHomologyMap ℤ 2
            (⟨sphere.val, sphere.property.1.continuous⟩ : C(OnePoint ℂ, Target))
            equatorRiemannSphereClass)) =
        (NativeFrozenBubblePayload.sphere (D := D) (p := p)
          (lower := Low) (upper := High) sphere hn ha).frozenLabelledClass
      rw [nativeFrozenSphereLabelledClass_eq_literal_absolute]
      exact PolygonClass.map_absolute_class_of_identity _ _ _ _
  | disc top hp d hn ha =>
      cases top
      · have hMap := ConcreteCategory.congr_hom
          (PolygonClass.map_disc (X := TopCat.of Target) (Y := TopCat.of Target)
            (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
            (by
              intro label z hz
              change z ∈ Labels label
              exact physicalProfile_coefficientLabels_subset
                G edge hRef upper hUpper a hR s ref label hz) false)
          (TopPair.singularHomologyMap
            (frozenLowerGraphPairMap G edge hRef upper hUpper a prof ref hprof href)
            Zₘ 2 d.val.relClass)
        have hRel := (frozenLowerGraphPairMap_coefficient_homology
          G edge hRef upper hUpper a prof ref hprof href d.val.relClass).trans
          (d.val.coefficientBoundary_relClass
            (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof))
        exact hMap.trans (congrArg (PolygonClass.disc (X := TopCat.of Target) Labels false) hRel)
      · have hMap := ConcreteCategory.congr_hom
          (PolygonClass.map_disc (X := TopCat.of Target) (Y := TopCat.of Target)
            (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
            (by
              intro label z hz
              change z ∈ Labels label
              exact physicalProfile_coefficientLabels_subset
                G edge hRef upper hUpper a hR s ref label hz) true)
          d.val.relClass
        exact hMap.trans (congrArg (PolygonClass.disc (X := TopCat.of Target) Labels true)
          (d.val.coefficientBoundary_relClass (Set.Subset.refl High)))

/-- The retained representative is uniquely characterized by its exact
coefficient image, in both directions. No scalar evaluation is used. -/
theorem frozenOutgoingGraphClass_eq_iff_coefficient
    (b : NativeFrozenBubblePayload D p (Track prof) High)
    (c : PolygonClass (TopCat.of Target) (GraphLabels ref)) :
    PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
      (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
        (by
          intro label z hz
          change z ∈ Labels label
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s ref label hz) c =
      (b.coefficientLabels
        (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof)
        (Set.Subset.refl High)).frozenLabelledClass ↔
      c = frozenOutgoingGraphClass G edge hRef upper hUpper a hR s prof ref hprof href b := by
  rw [← frozenOutgoingGraphClass_coefficient_readback
    G edge hRef upper hUpper a hR s prof ref hprof href b]
  exact (physicalProfile_coefficientClass_injective
    G edge hRef upper hUpper a hR s ref href).eq_iff

section SameActualForest

variable {ι : Type}
  {D₀ : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower₀ upper₀ : ChordInterval → Set (CylindricalTarget edge)}
  {input₀ output₀ : C(ChordInterval, CylindricalTarget edge)}
  {u₀ : ℕ → ContinuationStrip D₀ lower₀ upper₀ input₀ output₀}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u₀ δ N}
  (data : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
  (point : ι → ℝ × ℝ)
  (profiles : ι → ℝ → ℝ) (hProfiles : ∀ r, Continuous (profiles r))
  (filled : ι → CylindricalTarget edge)
  (T : OriginalRescaledMatchedBubbleTrees P
    (fun r ↦ ⟨data r, point r,
      cobordismFixedBoundaryLower (profiles r)
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)),
      JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s), filled r⟩))

/-- The exact same indexed original payload, now with its explicit
reference-graph integral representative. The original forest and all
frozen analytic fields are unchanged. -/
def originalOutgoingGraphNodeClass (i : Fin N) :
    PolygonClass (TopCat.of Target) (GraphLabels ref) :=
  frozenOutgoingGraphClass G edge hRef upper hUpper a hR s
    (profiles (T.forest.root i)) ref (hProfiles (T.forest.root i)) href (T.forest.bubble i)

/-- Read the representative back into the literal coefficientNodeClass
already used in the finite surgery. This is the same T and same node i. -/
theorem originalOutgoingGraphNodeClass_coefficient_readback (i : Fin N) :
    PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
      (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
        (by
          intro label z hz
          change z ∈ Labels label
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s ref label hz)
        (originalOutgoingGraphNodeClass G edge hRef upper hUpper a hR s ref href
          data point profiles hProfiles filled T i) =
      T.coefficientNodeClass
        (fun r ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a (profiles r))
        (fun _ ↦ Set.Subset.refl High) i := by
  exact frozenOutgoingGraphClass_coefficient_readback G edge hRef upper hUpper a hR s
    (profiles (T.forest.root i)) ref (hProfiles (T.forest.root i)) href (T.forest.bubble i)

/-- Equality to the same actual node representative is equivalent to its
literal coefficient identity, retaining arbitrary full polygon end data. -/
theorem originalOutgoingGraphNodeClass_eq_iff_coefficient
    (i : Fin N) (c : PolygonClass (TopCat.of Target) (GraphLabels ref)) :
    PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
      (GraphLabels ref) Labels (𝟙 (TopCat.of Target)) id
        (by
          intro label z hz
          change z ∈ Labels label
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s ref label hz) c =
      T.coefficientNodeClass
        (fun r ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a (profiles r))
        (fun _ ↦ Set.Subset.refl High) i ↔
      c = originalOutgoingGraphNodeClass G edge hRef upper hUpper a hR s ref href
        data point profiles hProfiles filled T i := by
  rw [← originalOutgoingGraphNodeClass_coefficient_readback
    G edge hRef upper hUpper a hR s ref href data point profiles hProfiles filled T i]
  exact (physicalProfile_coefficientClass_injective
    G edge hRef upper hUpper a hR s ref href).eq_iff

end SameActualForest

end ActualFrozenClass

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.frozenLowerGraphPairMap_coefficient_homology

#print axioms JainFirst.Unconditional.ContinuationLevelClass.frozenOutgoingGraphClass_coefficient_readback
#print axioms JainFirst.Unconditional.ContinuationLevelClass.frozenOutgoingGraphClass_eq_iff_coefficient
#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalOutgoingGraphNodeClass_coefficient_readback
#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalOutgoingGraphNodeClass_eq_iff_coefficient
