module

public import JainFirst.Floer.V4.PairExistence.HeightPairFlow
public import JainFirst.Floer.V4.PairExistence.EndpointSard
public import JainFirst.Floer.V4.Cards.GeneratorsSelection
public import JainFirst.Floer.V5.BraneParameters
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.SphereProduct

/-!
# Nondegenerate pair data on the actual graph branes

Sard's theorem is applied to the incidence family of the actual Hamiltonian
time-one maps. The model dimensions are checked for the three brane parameters
by counting darts. The selector gives the prescribed zero-Hamiltonian policy and
retains the reference almost complex structures on every decorated ordered pair.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

section SphereProduct

variable {D : Type} [Fintype D]
  {A B EA EB HA HB : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [FiniteDimensional ℝ EA] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HA] [TopologicalSpace HB]
  {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [CompactSpace A] [IA.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B] [IB.Boundaryless]

/-- Actual nondegenerate strip data of complementary dimension, with exactly the
given complex structures. The Hamiltonian can be chosen from the height family. -/
theorem exists_sphereHeight_nondegenerate_stripData
    (reference : StripData (sphereProductForm D)) (i₀ : A → D → UnitSphere)
    (i₁ : B → D → UnitSphere)
    (h₀ : ContMDiff IA (sphereProductModel D) ∞ i₀)
    (h₁ : ContMDiff IB (sphereProductModel D) ∞ i₁)
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB =
      Module.finrank ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    ∃ a : D → Vec3,
      NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB)
        (sphereHeightStripData reference a) i₀ i₁ := by
  let := IA.secondCountableTopology
  let := IB.secondCountableTopology
  let := ChartedSpace.secondCountable_of_sigmaCompact HA A
  let := ChartedSpace.secondCountable_of_sigmaCompact HB B
  obtain ⟨U, hU, hzero, hsurj⟩ := exists_isOpen_sphereHeightStripData_submersive reference
  let W : TopologicalSpace.Opens (D → Vec3) := ⟨U, hU⟩
  let : Nonempty W := ⟨⟨0, hzero⟩⟩
  let IP := 𝓘(ℝ, D → Vec3)
  let I := sphereProductModel D
  let F : W × A → D → UnitSphere := fun z ↦
    chordFlow (sphereHeightStripData reference z.1.val) 0 1 (i₀ z.2)
  have hF : ContMDiff (IP.prod IA) I ∞ F :=
    (contMDiff_chordFlow_sphereHeightStripData reference).comp
      ((contMDiff_subtype_val.comp contMDiff_fst).prodMk (h₀.comp contMDiff_snd))
  have hsub (z : W × A) : Surjective (mfderiv (IP.prod IA) I F z) := by
    intro v
    obtain ⟨d, hd⟩ := hsurj z.1 z.1.2 (i₀ z.2) v
    have hi : MDifferentiableAt IP (IP.prod IA) (fun a : W ↦ (a, z.2)) z.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have he := mfderiv_comp_apply z.1 (hF.mdifferentiableAt (by simp) (x := z)) hi d
    have hm : mfderiv IP (IP.prod IA) (fun a : W ↦ (a, z.2)) z.1 d = (d, 0) := by
      change mfderiv IP (IP.prod IA) (fun a : W ↦ (id a, (fun _ : W ↦ z.2) a)) z.1 d = (d, 0)
      rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
      rfl
    refine ⟨(d, 0), ?_⟩
    rw [← hm, ← he]
    change mfderiv IP I
      ((fun b : D → Vec3 ↦ chordFlow (sphereHeightStripData reference b) 0 1 (i₀ z.2)) ∘
        Subtype.val) z.1 d = v
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
    exact hd
  have h := dense_injective_mfderiv_endpointDifference F i₁ hF h₁ hsub hdim
  obtain ⟨a, ha⟩ := h.nonempty
  exact ⟨a.val, ha⟩

/-- The pair-existence premise with the actual endpoint equation and the reference J. -/
theorem exists_sphereProduct_nondegenerate_stripData
    (reference : StripData (sphereProductForm D)) (i₀ : A → D → UnitSphere)
    (i₁ : B → D → UnitSphere)
    (h₀ : ContMDiff IA (sphereProductModel D) ∞ i₀)
    (h₁ : ContMDiff IB (sphereProductModel D) ∞ i₁)
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB =
      Module.finrank ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    ∃ P : StripData (sphereProductForm D), P.complexStructure = reference.complexStructure ∧
      NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB) P i₀ i₁ := by
  obtain ⟨a, ha⟩ := exists_sphereHeight_nondegenerate_stripData reference i₀ i₁ h₀ h₁ hdim
  exact ⟨sphereHeightStripData reference a, rfl, ha⟩

end SphereProduct

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Actual graph brane maps, indexed by their smooth parameter manifold. -/
def decoratedBraneParam (X : V2.Label) : V5.braneSpace V E X → Dart E → UnitSphere :=
  match X with
  | .vertex => vertexBraneParam G φ
  | .edge => edgeBraneParam
  | .torus => torusBraneParam

theorem contMDiff_decoratedBraneParam (X : V2.Label) :
    ContMDiff (V5.braneModel V E X) (sphereProductModel (Dart E)) ∞
      (decoratedBraneParam G φ X) := by
  cases X
  · exact contMDiff_vertexBraneParam G φ
  · exact contMDiff_edgeBraneParam
  · exact contMDiff_torusBraneParam

omit [Fintype V] in
theorem range_decoratedBraneParam (X : V2.Label) :
    range (decoratedBraneParam G φ X) = V2.graphLabels G X := by
  cases X
  · exact range_vertexBraneParam G φ
  · exact range_edgeBraneParam
  · exact range_torusBraneParam

include G φ in
/-- Every actual parameter manifold has half the ambient dimension. -/
theorem decoratedBraneParam_half_dimension (X : V2.Label) :
    2 * Module.finrank ℝ (V5.braneModelSpace V E X) =
      Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := by
  have h := Fintype.card_congr (vertexDartEquiv G φ)
  cases X <;> simp [V5.braneModelSpace, Module.finrank_pi_fintype, Fintype.card_prod] at *
  all_goals omega

/-- Local existence for every ordered pair of actual decorated graph branes,
including coincident labels and empty products. -/
theorem exists_decoratedBrane_nondegenerate_stripData
    (X Y : Option V2.Label) (reference : StripData (sphereProductForm (Dart E))) :
    ∃ P : StripData (sphereProductForm (Dart E)),
      P.complexStructure = reference.complexStructure ∧
      NondegenerateChordEndpoints
        (I₀ := V5.braneModel V E (V2.decoration X)) (I₁ := V5.braneModel V E (V2.decoration Y))
        P (decoratedBraneParam G φ (V2.decoration X)) (decoratedBraneParam G φ (V2.decoration Y)) := by
  have hX := decoratedBraneParam_half_dimension G φ (V2.decoration X)
  have hY := decoratedBraneParam_half_dimension G φ (V2.decoration Y)
  exact exists_sphereProduct_nondegenerate_stripData reference _ _
    (contMDiff_decoratedBraneParam G φ (V2.decoration X))
    (contMDiff_decoratedBraneParam G φ (V2.decoration Y)) (by omega)

/-- Simultaneous nondegenerate pair choices with finite actual bases for all
decorated labels and the zero-Hamiltonian prescription. -/
theorem exists_selected_decoratedBrane_pairData
    (reference : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E)))
    (p : Dart E → UnitSphere) :
    ∃ pairs : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E)),
      ∃ _fG : ∀ X Y, Fintype
          (HamiltonianChord (pairs X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)),
        (∀ X Y, (pairs X Y).complexStructure = (reference X Y).complexStructure) ∧
        (∀ X Y, NondegenerateChordEndpoints
          (I₀ := V5.braneModel V E (V2.decoration X))
          (I₁ := V5.braneModel V E (V2.decoration Y)) (pairs X Y)
          (decoratedBraneParam G φ (V2.decoration X))
          (decoratedBraneParam G φ (V2.decoration Y))) ∧
        ∀ X Y, (∀ t x, (pairs X Y).hamiltonian (t, x) = 0) ↔
          ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty := by
  classical
  let i (X : Option V2.Label) := decoratedBraneParam G φ (V2.decoration X)
  have hr (X : Option V2.Label) : range (i X) = V2.decoratedLabels G X :=
    range_decoratedBraneParam G φ (V2.decoration X)
  choose raw hJ hraw using fun X Y ↦
    exists_decoratedBrane_nondegenerate_stripData G φ X Y (reference X Y)
  let pairs X Y := selectedStripData (raw X Y) p (range (i X)) (range (i Y))
  have hform := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hnd X Y : NondegenerateChordEndpoints
      (I₀ := V5.braneModel V E (V2.decoration X))
      (I₁ := V5.braneModel V E (V2.decoration Y)) (pairs X Y) (i X) (i Y) :=
    selectedStripData_nondegenerate (raw X Y) hform p (i X) (i Y) (fun _ ↦ hraw X Y)
  have hf X Y : Finite (HamiltonianChord (pairs X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) := by
    rw [← hr X, ← hr Y]
    exact finite_chords_of_nondegenerate_endpoints (pairs X Y) hform (i X) (i Y)
      (contMDiff_decoratedBraneParam G φ (V2.decoration X)).continuous
      (contMDiff_decoratedBraneParam G φ (V2.decoration Y)).continuous (hnd X Y)
  refine ⟨pairs, fun X Y ↦ @Fintype.ofFinite _ (hf X Y), ?_, hnd, ?_⟩
  · intro X Y
    exact (selectedStripData_complexStructure (raw X Y) p _ _).trans (hJ X Y)
  · intro X Y
    rw [← hr X, ← hr Y]
    exact selectedStripData_zero_iff (raw X Y) p _ _

end Graph

end JainFirst.Floer.V4
