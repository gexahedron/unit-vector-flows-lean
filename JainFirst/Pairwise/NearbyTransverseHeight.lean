module

public import JainFirst.Pairwise.SimultaneousHamiltonianImage
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# A common transverse height in a prescribed open set

First restrict the submersion neighbourhood, then discard a single
countable union of null sets. The lower parametrizations may differ.
All references over the selected Hamiltonian are retained.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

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

/-- The submersion neighbourhood is fixed before the open restriction.
The result holds for the entire countable family at one and the same vector. -/
theorem exists_nearby_simultaneous_height
    (reference : StripData (sphereProductForm D))
    (i₀ : ι → A → D → UnitSphere) (i₁ : ∀ i, B i → D → UnitSphere)
    (h₀ : ∀ i, ContMDiff IA (sphereProductModel D) ∞ (i₀ i))
    (h₁ : ∀ i, ContMDiff (IB i) (sphereProductModel D) ∞ (i₁ i))
    (hdim : ∀ i, finrank ℝ EA + finrank ℝ (EB i) =
      finrank ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    ∃ U : Set (D → Vec3), IsOpen U ∧ 0 ∈ U ∧
      ∀ O : Set (D → Vec3), IsOpen O → (U ∩ O).Nonempty →
        ∃ a ∈ U ∩ O, ∀ i, ∀ P : StripData (sphereProductForm D),
          NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB i)
            (sphereHeightStripData P a) (i₀ i) (i₁ i) := by
  let : SecondCountableTopology HA := IA.secondCountableTopology
  let : SecondCountableTopology A := ChartedSpace.secondCountable_of_sigmaCompact HA A
  let : ∀ i, SecondCountableTopology (HB i) := fun i ↦ (IB i).secondCountableTopology
  let : ∀ i, SecondCountableTopology (B i) :=
    fun i ↦ ChartedSpace.secondCountable_of_sigmaCompact (HB i) (B i)
  borelize (D → Vec3)
  obtain ⟨U, hU, hzero, hsurj⟩ := exists_isOpen_sphereHeightStripData_submersive reference
  refine ⟨U, hU, hzero, ?_⟩
  intro O hO hmeet
  let W : TopologicalSpace.Opens (D → Vec3) := ⟨U ∩ O, hU.inter hO⟩
  let : Nonempty W := Set.nonempty_coe_sort.mpr hmeet
  let IP := 𝓘(ℝ, D → Vec3)
  let I := sphereProductModel D
  let F (i : ι) : W × A → D → UnitSphere := fun z ↦
    chordFlow (sphereHeightStripData reference z.1.val) 0 1 (i₀ i z.2)
  have hF (i : ι) : ContMDiff (IP.prod IA) I ∞ (F i) :=
    (contMDiff_chordFlow_sphereHeightStripData reference).comp
      ((contMDiff_subtype_val.comp contMDiff_fst).prodMk ((h₀ i).comp contMDiff_snd))
  have hsub (i : ι) (z : W × A) : Surjective (mfderiv (IP.prod IA) I (F i) z) := by
    intro v
    obtain ⟨d, hd⟩ := hsurj z.1 z.1.2.1 (i₀ i z.2) v
    have hi : MDifferentiableAt IP (IP.prod IA) (fun a : W ↦ (a, z.2)) z.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have he := mfderiv_comp_apply z.1 ((hF i).mdifferentiableAt (by simp) (x := z)) hi d
    have hm : mfderiv IP (IP.prod IA) (fun a : W ↦ (a, z.2)) z.1 d = (d, 0) := by
      change mfderiv IP (IP.prod IA) (fun a : W ↦ (id a, (fun _ : W ↦ z.2) a)) z.1 d = (d, 0)
      rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
      rfl
    refine ⟨(d, 0), ?_⟩
    rw [← hm, ← he]
    change mfderiv IP I
      ((fun b : D → Vec3 ↦ chordFlow (sphereHeightStripData reference b) 0 1 (i₀ i z.2)) ∘
        Subtype.val) z.1 d = v
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
    exact hd
  choose S hnull hgood using fun i ↦
    exists_null_bad_endpointParameters (F i) (i₁ i) (hF i) (h₁ i) (hsub i) (hdim i)
  have hnullAll : IsNullSet IP (⋃ i, S i) := IsNullSet.iUnion hnull
  obtain ⟨a, ha⟩ := hnullAll.dense_compl.nonempty
  refine ⟨a.val, a.property, fun i P ↦ ?_⟩
  have haS : a ∉ S i := fun hi ↦ ha (mem_iUnion.mpr ⟨i, hi⟩)
  have hflow : chordFlow (sphereHeightStripData P a.val) 0 1 =
      chordFlow (sphereHeightStripData reference a.val) 0 1 := by
    have hH : (sphereHeightStripData P a.val).hamiltonian =
        (sphereHeightStripData reference a.val).hamiltonian := rfl
    unfold chordFlow chordVectorField
    rw [hH]
  unfold NondegenerateChordEndpoints chordEndpointPairs chordEndpointDifference
  rw [hflow]
  exact fun p hp ↦ hgood i a haS p hp

end JainFirst.Floer.V4

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq E] [Countable κ]
  (G : Graph V E) (φ : κ → ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Ω" => sphereProductForm (Dart E)

/-- Choose once inside the given open set. All indicated orderings and
both kinds of upper end use this same vector and retain their references. -/
theorem exists_common_nearby_end_height {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (reference : StripData Ω) :
    ∃ U : Set (Dart E → Vec3), IsOpen U ∧ 0 ∈ U ∧
      ∀ a₀ ∈ U, ∀ O ∈ 𝓝 a₀, ∃ a ∈ U ∩ O,
        ∀ j (i : Finset E × Bool) (P : StripData Ω),
          NondegenerateChordEndpoints (I₀ := Iᵥ) (I₁ := nativeStageModel i.1)
            (sphereHeightStripData P a) (vertexBraneParam G (φ j))
            (nativeTraceEndStageParam hR hsmall e i) := by
  let J := κ × (Finset E × Bool)
  have hdim (i : J) :
      finrank ℝ (V → Fin 3 → ℝ) +
        finrank ℝ ((i.2.1 → EuclideanSpace ℝ (Fin 2)) ×
          (StageEquatorDart i.2.1 → EuclideanSpace ℝ (Fin 1))) =
            finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    mixedStage_complementary_dimensions G (φ i.1) i.2.1
  obtain ⟨U, hU, hzero, hpick⟩ :=
    exists_nearby_simultaneous_height (ι := J) (IA := Iᵥ)
      (fun i ↦ nativeStageModel i.2.1) reference
      (fun i ↦ vertexBraneParam G (φ i.1)) (fun i ↦ nativeTraceEndStageParam hR hsmall e i.2)
      (fun i ↦ contMDiff_vertexBraneParam G (φ i.1))
      (fun i ↦ contMDiff_nativeTraceEndStageParam hR hsmall e i.2) hdim
  refine ⟨U, hU, hzero, ?_⟩
  intro a₀ ha₀ O hO
  obtain ⟨W, hw, ho, ha⟩ := mem_nhds_iff.mp hO
  obtain ⟨a, ha', hg⟩ := hpick W ho ⟨a₀, ha₀, ha⟩
  exact ⟨a, ⟨ha'.1, hw ha'.2⟩, fun j i P ↦ hg (j, i) P⟩

open Filter TrineAmbient Floer.SplitProduct

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem tendsto_split_axes (φ₀ : ∀ v, Fin 3 ≃ G.Incident v) :
    Tendsto (splitTorusAxes G φ₀) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (splitTorusAxes G φ₀) := by
    refine continuous_pi fun d ↦ ?_
    unfold splitTorusAxes
    split_ifs
    · change Continuous (fun ε : ℝ ↦ WithLp.toLp 2
        (Pi.single (0 : Fin 3) (-ε) : Fin 3 → ℝ))
      apply (PiLp.continuous_toLp 2 _).comp
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = 0
      · subst i
        simp only [Pi.single_eq_same]
        exact continuous_id.neg
      · simp only [Pi.single_eq_of_ne hi]
        exact continuous_const
    · exact continuous_const
  have h0 : splitTorusAxes G φ₀ 0 = 0 := by
    funext d
    simp [splitTorusAxes]
  simpa only [h0] using hc.tendsto 0

/-- At every sufficiently small positive split height choose a *single*
vector in the prescribed neighbourhood with both the original cardinal
bound and all the end transversality conclusions. -/
theorem exists_bounded_common_end_height
    (φ₀ : ∀ v, Fin 3 ≃ G.Incident v) {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (reference : StripData Ω) :
    ∀ᶠ ε : ℝ in 𝓝 0, 0 < ε → ε < Real.pi →
      ∀ D : StripData trineProductForm,
      (∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x) →
      ∀ O ∈ 𝓝 (splitTorusAxes G φ₀ ε), ∃ a ∈ O,
        (∀ P : StripData Ω, Finite (HamiltonianChord (sphereHeightStripData P a)
            G.vertexConstraint (edgeStage (∅ : Finset E))) ∧
          Nat.card (HamiltonianChord (sphereHeightStripData P a) G.vertexConstraint
            (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V) ∧
        ∀ j (i : Finset E × Bool) (P : StripData Ω),
          NondegenerateChordEndpoints (I₀ := Iᵥ) (I₁ := nativeStageModel i.1)
            (sphereHeightStripData P a) (vertexBraneParam G (φ j))
            (nativeTraceEndStageParam hR hsmall e i) := by
  obtain ⟨U, hU, hzero, hpick⟩ :=
    exists_common_nearby_end_height G φ hR hsmall e reference
  filter_upwards [(tendsto_split_axes G φ₀) (hU.mem_nhds hzero)] with ε hεU
  intro hε hπ D hH O hO
  have hc := nearby_torus_chord_bound G φ₀ D ε hH hε hπ
  obtain ⟨a, ha, hp⟩ := hpick (splitTorusAxes G φ₀ ε) hεU _ (inter_mem hO hc)
  exact ⟨a, ha.2.1, fun P ↦ ha.2.2 (sphereHeightStripData P a) (fun _ _ ↦ rfl), hp⟩

end JainFirst.Pairwise
