module

public import JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
public import JainFirst.Floer.NativePhysicalLowerDiscClassWitness
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
import all JainFirst.Pairwise.NativeGraphBreakRetracts
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Floer.StripClassCore

/-!
# Exact disc-factor Laurent splitting on the actual selected lower branch

The finite first-disc patch is globally assigned to the original graph
strip and its explicit complement, on the same extracted subsequence.
The latter is still the filled continuous map, not an asserted limiting
Floer strip. The integral equality supplies the two Laurent factors,
including the actual lower label and sign.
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

/-- On the exact original first-bubble lower branch, the native weight
equals the weight of the actual filled complement times the native
analytic disc monomial, for any commutative coefficient monoid units. -/
theorem actualStage_firstLowerDisc_unitMonomial_split
    {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip P input output} {z₀ : ℂ} {A : ℝ}
    (b : PhysicalFirstBubbleWitness u inclS false z₀ A)
    (d : HolomorphicDisc (sphereProductModel D) G.vertexConstraint (P.complexStructure.freezeSmooth 0))
    (hd : b.component = .inr d) :
    ∃ (r : ℝ) (_hr : 0 < r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(SQ,Ambient E))
        (hk₀ : ∀ x, k (x,0) ∈ G.vertexConstraint) (hk₁ : ∀ x, k (x,1) ∈ edgeStage s),
        let L := stripLabels G.vertexConstraint (edgeStage s)
        let l := stripParameter ((b.center n).re-b.scale n*R)
        let h := stripParameter ((b.center n).re+b.scale n*R)
        let m := chordParameter (b.scale n*R)
        let C := signedSquareClass L false true k hk₀ hk₁
        (∀ z ∈ Icc l h ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l h m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (b.center n).re (b.scale n) z) =
            (u (b.sub n)).map (lowerSeamSquareRead (b.center n).re (b.scale n) z)) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,1) = (u (b.sub n)).map (x,1)) ∧
        (u (b.sub n)).polygonClass = C + stageBoundaryDiscClass G s false d.val.relClass ∧
        ∀ {K : Type} [CommMonoid K] (x : E → Kˣ),
          (∏ e, x e ^ stageStripExponent G φ (u (b.sub n)) e) =
            (∏ e, x e ^ stageExponent G φ s C e) *
              ∏ e, x e ^ stageExponent G φ s (stageBoundaryDiscClass G s false d.val.relClass) e := by
  let br := capStageBrane G φ s false
  obtain ⟨hValid,hBoundary,_,hLabel⟩ := capStageBrane_geometry G φ s false
  let : br.model.Boundaryless := hBoundary
  let : IsManifold br.model ∞ br.carrier := hValid.1
  obtain ⟨R₀⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  have hcV := compact_of_compact_parameter (vertexParam G φ) (vertexParam_surjective G φ)
  obtain ⟨r,hr,R,hrR,hC⟩ := b.exists_eventually_lowerDisc_classDifference
    (IN := br.model) (j := br.embedding) R₀ hcV sympS hValid.2.1 hLabel
    (sphereProductInclusion_isometry D) d hd
  refine ⟨r,hr,R,hrR,?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hE,hUpper,hClass⟩ := hn
  let C := signedSquareClass (stripLabels G.vertexConstraint (edgeStage s)) false true k hk₀ hk₁
  have hC' : (u (b.sub n)).polygonClass = C + stageBoundaryDiscClass G s false d.val.relClass := by
    have H := sub_eq_iff_eq_add.mp hClass
    have hRead : lowerNativeDiscLabelClass G.vertexConstraint (edgeStage s) d.val.relClass =
        stageBoundaryDiscClass G s false d.val.relClass := by
      unfold lowerNativeDiscLabelClass stageBoundaryDiscClass
      rfl
    rw [← hRead]
    exact H.trans (add_comm _ _)
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hE,hUpper,hC',fun {K} _ x ↦ ?_⟩
  unfold stageStripExponent
  rw [hC', map_add]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  rfl

end JainFirst.Pairwise.GraphCoefficients
