module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The selected edge self pair has a chord (positive control, Gate 6 R1b)

The time-one flow of the selected height pair is a product of sphere rotations
(`chordFlow_eq_productRotation_of_height`). Chords depend only on the Hamiltonian
(`chordOfSameHamiltonian`), so the conclusion holds for the v1.3 edge self pair (relative family). On the edge factor of an edge `e` the chord
equation for the antidiagonal brane reads `R_{(e,0)} y = R_{(e,1)} y`, which the axis of the
rotation `R_{(e,1)}⁻¹ R_{(e,0)}` solves. Hence `D⋆ a` has an edge self chord for every seed
parameter `a`; this is the field `edgeSelfNonempty`.
-/

public noncomputable section

open Set Metric TauCeti WithLp
open scoped ContDiff Manifold Matrix

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- A rotation of `ℝ³` has a fixed unit vector (`det (g - 1) = 0` in odd dimension). -/
theorem exists_unit_mulVec_eq_self (g : SO₃) :
    ∃ y : UnitSphere, (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (y : Vec3) = ofLp (y : Vec3) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  have hmem := Matrix.mem_specialOrthogonalGroup_iff.mp g.2
  have hdet : A.det = 1 := hmem.2
  have horth : A * A.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem.1
  have h1 : A - 1 = A * (1 - A.transpose) := by rw [mul_sub, mul_one, horth]
  have h2 : (1 - A.transpose).det = (1 - A).det := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - A.transpose = (1 - A).transpose by
      rw [Matrix.transpose_sub, Matrix.transpose_one], Matrix.det_transpose]
  have h3 : (1 - A).det = -(A - 1).det := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - A = -(A - 1) by abel, Matrix.det_neg]
    simp only [Fintype.card_fin]
    ring
  have hzero : (A - 1).det = 0 := by
    have h := congrArg Matrix.det h1
    rw [Matrix.det_mul, hdet, one_mul, h2, h3] at h
    linarith
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hfix : A *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker
  set u : Vec3 := toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv (by simpa [u] using congrArg ofLp h)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨⟨‖u‖⁻¹ • u, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · change A *ᵥ ofLp (‖u‖⁻¹ • u) = ofLp (‖u‖⁻¹ • u)
    rw [ofLp_smul, Matrix.mulVec_smul]
    change ‖u‖⁻¹ • (A *ᵥ v) = ‖u‖⁻¹ • v
    rw [hfix]

/-- Two rotations of the round sphere agree at some point: a fixed point of `g₁⁻¹ g₀`. -/
theorem exists_sphereRotation_eq (g₀ g₁ : SO₃) :
    ∃ y : UnitSphere, TiltedTorus.sphereRotation g₀ y = TiltedTorus.sphereRotation g₁ y := by
  obtain ⟨y, hfix⟩ := exists_unit_mulVec_eq_self (g₁⁻¹ * g₀)
  refine ⟨y, ?_⟩
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates, TiltedTorus.sphereRotation_coordinates]
  have key : ((g₁ * (g₁⁻¹ * g₀) : SO₃) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (y : Vec3) =
      (g₁ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (((g₁⁻¹ * g₀ : SO₃) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (y : Vec3)) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [mul_inv_cancel_left, hfix] at key
  exact key

/-- The antipode on the round sphere. -/
private def sphereNeg (p : UnitSphere) : UnitSphere :=
  ⟨-(p : Vec3), by simp⟩

private theorem ofLp_sphereRotation_neg (g : SO₃) (p : UnitSphere) :
    ofLp (TiltedTorus.sphereRotation g (sphereNeg p) : Vec3) =
      -ofLp (TiltedTorus.sphereRotation g p : Vec3) := by
  rw [TiltedTorus.sphereRotation_coordinates, TiltedTorus.sphereRotation_coordinates]
  change (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (-(p : Vec3)) = _
  rw [ofLp_neg, Matrix.mulVec_neg]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The selected height edge self pair has at least one chord. -/
theorem nonempty_roundGraphHeight_edgeSelfChords :
    Nonempty (HamiltonianChord (roundGraphHeightPairData G φ (some .edge) (some .edge))
      (V2.decoratedLabels G (some .edge)) (V2.decoratedLabels G (some .edge))) := by
  let A := roundGraphHeightPairData G φ (some .edge) (some .edge)
  let a := roundGraphHeightAxes G φ (some .edge) (some .edge)
  let g : Dart E → SO₃ := fun d ↦ sphereHeightRotation (a d) (1 - 0)
  have hflow : chordFlow A 0 1 = TiltedTorus.productRotation g :=
    chordFlow_eq_productRotation_of_height A a
      (roundGraphHeightPairData_vectorField G φ (some .edge) (some .edge)) 0 1
  choose y hy using fun e : E ↦ exists_sphereRotation_eq (g (e, false)) (g (e, true))
  let x : Dart E → UnitSphere := fun d ↦ if d.2 then sphereNeg (y d.1) else y d.1
  have hx : x ∈ V2.decoratedLabels G (some .edge) := by
    change ∀ e : E, (x (e, true) : Vec3) = -(x (e, false) : Vec3)
    intro e
    rfl
  have hfx : chordFlow A 0 1 x ∈ V2.decoratedLabels G (some .edge) := by
    rw [hflow]
    change ∀ e : E, (TiltedTorus.sphereRotation (g (e, true)) (x (e, true)) : Vec3) =
      -(TiltedTorus.sphereRotation (g (e, false)) (x (e, false)) : Vec3)
    intro e
    apply ofLp_injective (p := 2)
    change ofLp (TiltedTorus.sphereRotation (g (e, true)) (sphereNeg (y e)) : Vec3) =
      ofLp (-(TiltedTorus.sphereRotation (g (e, false)) (y e) : Vec3))
    rw [ofLp_sphereRotation_neg, ofLp_neg, hy e]
  exact ⟨(chordInitialEquiv A (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (L₀ := V2.decoratedLabels G (some .edge)) (L₁ := V2.decoratedLabels G (some .edge))).symm
      ⟨x, by unfold chordInitialPoints; exact ⟨hx, hfx⟩⟩⟩

/-- Chords depend on the pair data only through the Hamiltonian. -/
def chordOfSameHamiltonian {P Q : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
    (h : P.hamiltonian = Q.hamiltonian) {L₀ L₁ : Set (Dart E → UnitSphere)}
    (g : HamiltonianChord Q L₀ L₁) : HamiltonianChord P L₀ L₁ :=
  ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    exact ⟨h₀, h₁, hs, fun t ht ↦ by simpa only [h] using hv t ht⟩⟩

/-- **Spec field `edgeSelfNonempty`** (Gate 6 R1b): `D⋆ a` has an edge self chord, for every
seed parameter `a` (v1.3: the edge self pair is the relative pair, with the height Hamiltonian). -/
theorem selectedGeometry_edgeSelfNonempty (a : V5.Native.HamiltonianSeedParameters) :
    Nonempty ((selectedGeometry G φ a).Generators (some .edge) (some .edge)) := by
  rw [selectedGeometry_generators]
  obtain ⟨g⟩ := nonempty_roundGraphHeight_edgeSelfChords G φ
  exact ⟨chordOfSameHamiltonian (selectedPair_hamiltonian G φ _ _) g⟩

end JainFirst.Unconditional.Polygon
