module

public import JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.BackgroundBraneCore

/-! A single topological lower-boundary label for every moving planar test curve.
It is the actual cylinder over the graph vertex constraint. Its integral brane
is pulled back once; no choice is made for each curve or continuation parameter. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst.Pairwise.GraphCoefficients

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual cylindrical ambient space used in the one-edge comparisons. -/
abbrev Cylinder (E : Type) := ℂ × Ambient E

/-- All moving planar test branes lie in this one fixed topological label. -/
def cylinderLabel : Set (Cylinder E) := {p | p.2 ∈ G.vertexConstraint}

abbrev cylinderPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Cylinder E)) (cylinderLabel G)

/-- The actual projection of pairs forgets the planar coordinate. -/
def cylinderProjection : cylinderPair G ⟶ vertexPair G :=
  TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.snd) (fun _ hx ↦ hx)

theorem cylinderProjection_fst : TopPair.Hom.fst (cylinderProjection G) =
    TopCat.ofHom (ContinuousMap.snd : C(Cylinder E, Ambient E)) := by
  dsimp only [cylinderProjection]
  erw [TopPair.ofSubsetMap_fst]

/-- Pull back the same integer ambient background to the actual cylindrical ambient space. -/
def cylinderBackground : CohomologyTwo (ModuleCat.of ℤ (E → ℤ)) (TopCat.of (Cylinder E)) :=
  TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(Cylinder E, Ambient E)))
    2 (background (E := E))

/-- The actual common integral brane on the fixed cylinder label. -/
def cylinderBrane : BackgroundBrane (cylinderPair G) (ModuleCat.of ℤ (E → ℤ))
    (cylinderBackground (E := E)) :=
  ⟨TopPair.singularCohomologyMap (cylinderProjection G) 2 (branes G φ none).val, by
    have hb := ((branes G φ none).pullback (cylinderProjection G)).property
    exact hb.trans (by rw [cylinderProjection_fst]; rfl)⟩

/-- The cylinder label has exactly the original graph vertex evaluations. -/
theorem cylinderBrane_evaluate (c : ↥((cylinderPair G).singularHomology Zₘ 2)) :
    (cylinderBrane G φ).evaluate c =
      vertexDegrees G φ (TopPair.singularHomologyMap (cylinderProjection G) Zₘ 2 c) := by
  change ((branes G φ none).pullback (cylinderProjection G)).evaluate c = _
  exact (BackgroundBrane.evaluate_pullback (branes G φ none) (cylinderProjection G) c).trans
    (branes_evaluate G φ none (TopPair.singularHomologyMap (cylinderProjection G) Zₘ 2 c))

/-- Every actual planar test curve times the vertex constraint uses that same label. -/
theorem testCurve_subset_cylinder (γ : Set ℂ) :
    Set.prod γ G.vertexConstraint ⊆ cylinderLabel G := fun _ h ↦ h.2

end JainFirst.Pairwise.GraphCoefficients
