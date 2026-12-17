module

public import JainFirst.Pairwise.EndpointNullParameters
public import JainFirst.Floer.V4.PairExistence.HeightPairFlow
public import JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate

/-!
# One Hamiltonian image transverse to a countable family of compact branes

Independent height rotations are submersive in their parameters near zero,
uniformly over the compact sphere product. For each upper brane the bad
parameters lie in a null set. Their countable union is null, so one actual
height Hamiltonian gives nondegenerate endpoint intersections for every
member of the family at once. The Hamiltonian is not chosen separately for
the different upper supports.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {D ι A EA HA : Type} [Fintype D] [Countable ι]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [CompactSpace A] [IA.Boundaryless]
  {B EB HB : ι → Type}
  [∀ i, NormedAddCommGroup (EB i)] [∀ i, NormedSpace ℝ (EB i)]
  [∀ i, FiniteDimensional ℝ (EB i)] [∀ i, TopologicalSpace (HB i)]
  (IB : ∀ i, ModelWithCorners ℝ (EB i) (HB i))
  [∀ i, TopologicalSpace (B i)] [∀ i, ChartedSpace (HB i) (B i)]
  [∀ i, IsManifold (IB i) ∞ (B i)] [∀ i, CompactSpace (B i)]
  [∀ i, (IB i).Boundaryless]

/-- A single actual height Hamiltonian has nondegenerate endpoint pairs with
every compact upper brane in a countable family. -/
theorem exists_sphereHeight_simultaneous_nondegenerate_stripData
    (reference : StripData (sphereProductForm D)) (i₀ : A → D → UnitSphere)
    (i₁ : ∀ i, B i → D → UnitSphere)
    (h₀ : ContMDiff IA (sphereProductModel D) ∞ i₀)
    (h₁ : ∀ i, ContMDiff (IB i) (sphereProductModel D) ∞ (i₁ i))
    (hdim : ∀ i, finrank ℝ EA + finrank ℝ (EB i) =
      finrank ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    ∃ a : D → Vec3, ∀ i,
      NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB i)
        (sphereHeightStripData reference a) i₀ (i₁ i) := by
  let : SecondCountableTopology HA := IA.secondCountableTopology
  let : SecondCountableTopology A := ChartedSpace.secondCountable_of_sigmaCompact HA A
  let : ∀ i, SecondCountableTopology (HB i) := fun i ↦ (IB i).secondCountableTopology
  let : ∀ i, SecondCountableTopology (B i) :=
    fun i ↦ ChartedSpace.secondCountable_of_sigmaCompact (HB i) (B i)
  borelize (D → Vec3)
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
  choose S hnull hgood using fun i ↦
    exists_null_bad_endpointParameters F (i₁ i) hF (h₁ i) hsub (hdim i)
  have hnullAll : IsNullSet IP (⋃ i, S i) := IsNullSet.iUnion hnull
  obtain ⟨a, ha⟩ := hnullAll.dense_compl.nonempty
  refine ⟨a.val, fun i p hp ↦ ?_⟩
  have haS : a ∉ S i := fun hi ↦ ha (mem_iUnion.mpr ⟨i, hi⟩)
  exact hgood i a haS p hp

/-- The same single image has finite native chord carriers against every
upper support, with no pair-dependent change of Hamiltonian. -/
theorem exists_sphereHeight_simultaneous_finite_chords
    (reference : StripData (sphereProductForm D)) (i₀ : A → D → UnitSphere)
    (i₁ : ∀ i, B i → D → UnitSphere)
    (h₀ : ContMDiff IA (sphereProductModel D) ∞ i₀)
    (h₁ : ∀ i, ContMDiff (IB i) (sphereProductModel D) ∞ (i₁ i))
    (hdim : ∀ i, finrank ℝ EA + finrank ℝ (EB i) =
      finrank ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    ∃ a : D → Vec3,
      (∀ i, NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB i)
        (sphereHeightStripData reference a) i₀ (i₁ i)) ∧
      ∀ i, Finite (HamiltonianChord (sphereHeightStripData reference a)
        (range i₀) (range (i₁ i))) := by
  obtain ⟨a, ha⟩ := exists_sphereHeight_simultaneous_nondegenerate_stripData IB
    reference i₀ i₁ h₀ h₁ hdim
  refine ⟨a, ha, fun i ↦ ?_⟩
  exact finite_chords_of_nondegenerate_endpoints (sphereHeightStripData reference a)
    (sphereProductForm_isSymplectic D).isNondegenerate i₀ (i₁ i)
    h₀.continuous (h₁ i).continuous (ha i)

end JainFirst.Floer.V4
