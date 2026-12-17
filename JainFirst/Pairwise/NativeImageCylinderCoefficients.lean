module

public import JainFirst.Pairwise.NativeGraphImageCoefficients
import all JainFirst.BackgroundBraneCore

/-! The fixed lower label in the two-ended comparison is the actual cylinder
above the moved vertex condition. Projection transports its integral lift once
for every planar test curve and every end fibre. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients

open CoefficientTransport
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (h : Ambient E ≃ₜ Ambient E)
    (H : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h : C(Ambient E, Ambient E)))

/-- The literal common lower boundary label after the fixed Hamiltonian displacement. -/
def imageCylinderLabel : Set (Cylinder E) := {p | p.2 ∈ h '' G.vertexConstraint}

abbrev imageCylinderPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Cylinder E)) (imageCylinderLabel G h)

/-- Projection from the moved cylinder to the actual moved vertex pair. -/
def imageCylinderProjection : imageCylinderPair G h ⟶ imageLabelPair G h none :=
  TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.snd) (fun _ hx ↦ hx)

@[simp] theorem imageCylinderProjection_fst :
    TopPair.Hom.fst (imageCylinderProjection G h) =
      TopCat.ofHom (ContinuousMap.snd : C(Cylinder E, Ambient E)) := by
  dsimp only [imageCylinderProjection]
  erw [TopPair.ofSubsetMap_fst]

/-- The same cylindrical ambient background, with the transported vertex lift. -/
def imageCylinderBrane :
    BackgroundBrane (imageCylinderPair G h) (ModuleCat.of ℤ (E → ℤ))
      (cylinderBackground (E := E)) :=
  ⟨((imageBranes G φ h H none).pullback (imageCylinderProjection G h)).val, by
    have hb := ((imageBranes G φ h H none).pullback (imageCylinderProjection G h)).property
    exact hb.trans (by rw [imageCylinderProjection_fst]; rfl)⟩

/-- Cylinder weights evaluate the original vertex character after the two literal projections. -/
theorem imageCylinderBrane_evaluate
    (B : ↥((imageCylinderPair G h).singularHomology Zₘ 2)) :
    (imageCylinderBrane G φ h H).evaluate B =
      vertexDegrees G φ
        (TopPair.singularHomologyMap (imagePairIso G.vertexConstraint h).inv Zₘ 2
          (TopPair.singularHomologyMap (imageCylinderProjection G h) Zₘ 2 B)) := by
  change ((imageBranes G φ h H none).pullback (imageCylinderProjection G h)).evaluate B = _
  exact (BackgroundBrane.evaluate_pullback (imageBranes G φ h H none)
    (imageCylinderProjection G h) B).trans
    (imageBranes_evaluate G φ h H none _ )

/-- Every moving planar test curve uses this one coefficient label. -/
theorem imageTestCurve_subset_cylinder (γ : Set ℂ) :
    Set.prod γ (h '' G.vertexConstraint) ⊆ imageCylinderLabel G h := fun _ hx ↦ hx.2

/-- A fixed end fibre is a literal map into the same cylinder pair. -/
def imageCylinderSlice (z : ℂ) : imageLabelPair G h none ⟶ imageCylinderPair G h :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.const (Ambient E) z).prodMk (ContinuousMap.id (Ambient E))))
    (fun _ hx ↦ hx)

/-- The end inclusion followed by projection is exactly the identity pair map. -/
theorem imageCylinderSlice_projection (z : ℂ) :
    imageCylinderSlice G h z ≫ imageCylinderProjection G h = 𝟙 (imageLabelPair G h none) := by
  dsimp only [imageCylinderSlice, imageCylinderProjection]
  rw [← TopPair.ofSubsetMap_comp _ _ _ _ (fun x hx ↦ hx)]
  change TopPair.ofSubsetMap (𝟙 (TopCat.of (Ambient E))) _ = _
  exact TopPair.ofSubsetMap_id _

/-- The cylinder character restricts to the transported vertex character at every end,
with no end-dependent choice of a lift. -/
theorem imageCylinderBrane_evaluate_slice (z : ℂ)
    (B : ↥((imageLabelPair G h none).singularHomology Zₘ 2)) :
    (imageCylinderBrane G φ h H).evaluate
        (TopPair.singularHomologyMap (imageCylinderSlice G h z) Zₘ 2 B) =
      (imageBranes G φ h H none).evaluate B := by
  change ((imageBranes G φ h H none).pullback (imageCylinderProjection G h)).evaluate _ = _
  rw [BackgroundBrane.evaluate_pullback]
  have hm :
      TopPair.singularHomologyMap (imageCylinderSlice G h z) Zₘ 2 ≫
        TopPair.singularHomologyMap (imageCylinderProjection G h) Zₘ 2 =
          𝟙 ((imageLabelPair G h none).singularHomology Zₘ 2) := by
    rw [← TopPair.singularHomologyMap_comp, imageCylinderSlice_projection,
      TopPair.singularHomologyMap_id]
  exact congrArg (imageBranes G φ h H none).evaluate (ConcreteCategory.congr_hom hm B)

/-- The actual return map fixes the planar coordinate and undoes the ambient image map. -/
def imageCylinderReturn : imageCylinderPair G h ⟶ cylinderPair G :=
  TopPair.ofSubsetMap
    (TopCat.ofHom (ContinuousMap.fst.prodMk
      ((h.symm : C(Ambient E, Ambient E)).comp ContinuousMap.snd)))
    (fun p hp ↦ by
      obtain ⟨x, hx, he⟩ := hp
      change h.symm p.2 ∈ G.vertexConstraint
      rw [← he, h.symm_apply_apply]
      exact hx)

/-- Returning on the cylinder and projecting is the same actual map of pairs
as projecting first and returning on the vertex pair. -/
theorem imageCylinderReturn_projection :
    imageCylinderReturn G h ≫ cylinderProjection G =
      imageCylinderProjection G h ≫ (imagePairIso G.vertexConstraint h).inv := by
  dsimp only [imageCylinderReturn, cylinderProjection, imageCylinderProjection, imagePairIso]
  rw [TopPair.ofSubsetIso_inv]
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_eq
  rfl

/-- On every actual relative cylinder class, the new character is the old cylinder
character evaluated after the actual return map. -/
theorem imageCylinderBrane_evaluate_return
    (B : ↥((imageCylinderPair G h).singularHomology Zₘ 2)) :
    (imageCylinderBrane G φ h H).evaluate B =
      (cylinderBrane G φ).evaluate
        (TopPair.singularHomologyMap (imageCylinderReturn G h) Zₘ 2 B) := by
  rw [imageCylinderBrane_evaluate, cylinderBrane_evaluate]
  have hm :
      TopPair.singularHomologyMap (imageCylinderProjection G h) Zₘ 2 ≫
        TopPair.singularHomologyMap (imagePairIso G.vertexConstraint h).inv Zₘ 2 =
      TopPair.singularHomologyMap (imageCylinderReturn G h) Zₘ 2 ≫
        TopPair.singularHomologyMap (cylinderProjection G) Zₘ 2 := by
    erw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
      imageCylinderReturn_projection]
  exact congrArg (vertexDegrees G φ) (ConcreteCategory.congr_hom hm B)

end JainFirst.Pairwise.GraphCoefficients
