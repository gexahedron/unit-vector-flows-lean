module

public import JainFirst.Unconditional.MovingTotalHomotopy.Sew
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts

/-! Evaluate the tracked integral sum with the very same inverse-circulation character. -/

@[expose] public noncomputable section

open Filter Topology AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
  JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Img" => movingCoefficientHeightImage hRef upper hUpper a
local notation "P₀" => originalHeightData hRef upper hUpper a (∅,false)
local notation "ImgHt" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "Common" => commonLabels G edge Img hR s
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "Ucoeff" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "Weight" f:max => installedContinuationWeight G φ edge hRef upper hUpper hR s a f
local notation "piece" D:max i:max o:max => ContinuationStrip D
  (fun _ ↦ Low) (fun _ ↦ Ucoeff) i o

private theorem cast_preserves_sum {X : Type} [TopologicalSpace X]
    {L H : Bool → Set X} (h : L = H) (u v : PolygonClass (TopCat.of X) L) :
    cast (congrArg (fun B : Bool → Set X ↦ ↥(PolygonClass (TopCat.of X) B)) h) (u+v) =
      cast (congrArg (fun B : Bool → Set X ↦ ↥(PolygonClass (TopCat.of X) B)) h) u +
        cast (congrArg (fun B : Bool → Set X ↦ ↥(PolygonClass (TopCat.of X) B)) h) v := by
  subst H
  rfl

theorem product_of_sewn (f : E → Kˣ)
    {D D₁ D₂ : Floer.ContinuationData Form} {i m o : C(CI,Target)}
    (z : piece D i o) (u : piece D₁ m o) (v : piece D₂ i m)
    (hc : z.polygonClass = u.polygonClass + v.polygonClass) :
    (Weight f) z = (Weight f) u * (Weight f) v := by
  unfold installedContinuationWeight installedClassWeight installedMovingCoefficientClass
  rw [hc,cast_preserves_sum (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s).symm,
    map_add,neg_add,ofAdd_add,map_mul]

include φ in
theorem class_of_tracks [Fintype V]
    {D₁ D₂ : Floer.ContinuationData Form} {i m o : C(CI,Target)}
    (u : piece D₁ m o) (v : piece D₂ i m)
    {c : ℝ → C(Sq,Target)} {l r : ℝ → ℝ}
    (h : Tracks u.map v.map c l r) (hd : Tendsto (fun R ↦ r R - l R) atTop atTop)
    (ho : ∀ᶠ R in atTop, ∀ t, c R (chordStart,t) = o t)
    (hi : ∀ᶠ R in atTop, ∀ t, c R (chordFinish,t) = i t) :
    ∀ᶠ R in atTop, ∀ {D : Floer.ContinuationData Form} (z : piece D i o),
      z.map = c R → z.polygonClass = u.polygonClass + v.polygonClass := by
  obtain ⟨ret⟩ := nonempty_movingCoefficientSquareNeighborhoodRetracts
    G φ edge hRef upper hUpper a hR s ⟨_,u.atLower 0⟩ ⟨_,u.atUpper 0⟩
  have hc₀ : IsClosed Low := isClosed_movingCoefficientLower G edge hRef upper hUpper a
  have hc₁ : IsClosed Ucoeff := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have he := h.classes ret hc₀ hc₁ hd u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atInput t).trans (v.atOutput t).symm)
    (ho.mono fun _ hr t ↦ (hr t).trans (u.atOutput t).symm)
    (hi.mono fun _ hr t ↦ (hr t).trans (v.atInput t).symm)
  filter_upwards [he] with R hn D z hz
  rw [continuation_polygonClass_eq_signedSquareClass z,continuation_polygonClass_eq_signedSquareClass u,
    continuation_polygonClass_eq_signedSquareClass v]
  rw [← hz] at hn
  exact hn z.atLower z.atUpper

end JainFirst.Unconditional.MovingTotalHomotopy
