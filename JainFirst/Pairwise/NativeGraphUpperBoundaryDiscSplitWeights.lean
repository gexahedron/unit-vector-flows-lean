module

public import JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
public import JainFirst.Floer.NativePhysicalUpperDiscClassWitness
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
import all JainFirst.Pairwise.NativeGraphBreakRetracts
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Floer.StripClassCore

/-!
# Exact disc-factor Laurent splitting on the actual selected upper branch

The finite first-disc patch is globally assigned to the original graph
strip and its explicit complement, on the same extracted subsequence.
The latter is still the filled continuous map, not an asserted limiting
Floer strip. The integral equality supplies the two Laurent factors,
including the actual upper label and sign.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "inclS" => sphereProductInclusion D
local notation "SQ" => ChordInterval × ChordInterval

/-- On the exact original first-bubble upper branch, the native weight
equals the weight of the actual filled complement times the native
analytic disc monomial, for any commutative coefficient monoid units. -/
theorem actualStage_firstUpperDisc_unitMonomial_split
    {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip P input output} {z₀ : ℂ} {A : ℝ}
    (b : PhysicalFirstBubbleWitness u inclS true z₀ A)
    (d : HolomorphicDisc (sphereProductModel D) (edgeStage s) (P.complexStructure.freezeSmooth 1))
    (hd : b.component = .inr d) :
    ∃ (r : ℝ) (_hr : 0 < r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(SQ,Ambient E))
        (hk₀ : ∀ x, k (x,0) ∈ G.vertexConstraint) (hk₁ : ∀ x, k (x,1) ∈ edgeStage s),
        let L := stripLabels G.vertexConstraint (edgeStage s)
        let l := stripParameter ((b.center n).re-b.scale n*R)
        let h := stripParameter ((b.center n).re+b.scale n*R)
        let m := chordParameter (1-b.scale n*R)
        let C := signedSquareClass L false true k hk₀ hk₁
        (∀ z ∈ Icc l h ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l h m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (b.center n).re (b.scale n) z) =
            (u (b.sub n)).map (upperSeamSquareRead (b.center n).re (b.scale n) z)) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,0) = (u (b.sub n)).map (x,0)) ∧
        (u (b.sub n)).polygonClass = C + stageBoundaryDiscClass G s true d.val.relClass ∧
        ∀ {K : Type} [CommMonoid K] (x : E → Kˣ),
          (∏ e, x e ^ stageStripExponent G φ (u (b.sub n)) e) =
            (∏ e, x e ^ stageExponent G φ s C e) *
              ∏ e, x e ^ stageExponent G φ s (stageBoundaryDiscClass G s true d.val.relClass) e := by
  let br := capStageBrane G φ s true
  obtain ⟨hValid,hBoundary,_,hLabel⟩ := capStageBrane_geometry G φ s true
  let : br.model.Boundaryless := hBoundary
  let : IsManifold br.model ∞ br.carrier := hValid.1
  obtain ⟨R₀⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  have hcS := compact_of_compact_parameter (stageParam s) (stageParam_surjective s)
  obtain ⟨r,hr,R,hrR,hC⟩ := b.exists_eventually_upperDisc_classDifference
    (IN := br.model) (j := br.embedding) R₀ hcS sympS hValid.2.1 hLabel
    (sphereProductInclusion_isometry D) d hd
  refine ⟨r,hr,R,hrR,?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hE,hLower,hClass⟩ := hn
  let C := signedSquareClass (stripLabels G.vertexConstraint (edgeStage s)) false true k hk₀ hk₁
  have hC' : (u (b.sub n)).polygonClass = C + stageBoundaryDiscClass G s true d.val.relClass := by
    have H := sub_eq_iff_eq_add.mp hClass
    have hRead : upperNativeDiscLabelClass G.vertexConstraint (edgeStage s) d.val.relClass =
        stageBoundaryDiscClass G s true d.val.relClass := by
      unfold upperNativeDiscLabelClass stageBoundaryDiscClass
      rfl
    rw [← hRead]
    exact H.trans (add_comm _ _)
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hE,hLower,hC',fun {K} _ x ↦ ?_⟩
  unfold stageStripExponent
  rw [hC', map_add]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  rfl

end JainFirst.Pairwise.GraphCoefficients
