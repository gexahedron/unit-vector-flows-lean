module

public import JainFirst.MaslovTwoEvaluationCompactness
public import JainFirst.StableExtraction3Minimal

/-!
# The fixed-structure compactness input for disc counts

Only one complex structure and one positive area enter the disc-count route.
The precise remaining extraction statement is recorded as a proposition, rather
than as a structure carrying unproved fields. The old variable-structure compactness
input implies it. Moving boundary marks and fixed class labels then pass to a limit
using only this fixed-structure statement.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Sequential no-bubble compactness at one fixed complex structure and one fixed
area, including smooth convergence after reparametrization and eventual class equality.
This is an open analytic input, not an asserted compactness theorem. -/
def FixedDiscSequentialCompactness (form : SmoothTwoForm I M) (L : Set M)
    (J : SmoothAlmostComplexStructure I M) (A : ℝ) : Prop :=
  ∀ u : ℕ → HolomorphicDisc I L J, (∀ n, (u n).val.area form = A) →
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I L J), StrictMono σ ∧
      v.val.area form = A ∧
      DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧
      ∀ᶠ n in atTop, (u (σ n)).val.relClass = v.val.relClass

/-- A constant sequence of almost complex structures converges in every chart derivative. -/
theorem structuresConverge_const (J : SmoothAlmostComplexStructure I M) :
    StructuresConverge (fun _ : ℕ ↦ J) J := by
  intro x s hs hsrc k U hU
  exact Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hU

section FromVariableCompactness

variable [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

omit [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ F] [I'.Boundaryless] [CompactSpace N] [IsManifold I' ∞ N] in
/-- The earlier variable-structure compactness input specializes to the exact
fixed-structure input. The disc threshold and the strict sphere bound are explicit. -/
theorem fixedDiscSequentialCompactness_of_minimalDiscCompactness
    (hL : hform.IsLagrangianEmbedding I' j) (hcompact : MinimalDiscCompactness hL)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I (range j) J,
      v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J,
      (∃ x y, v.val x ≠ v.val y) → A < v.area form) :
    FixedDiscSequentialCompactness form (range j) J A := by
  intro u hu
  exact hcompact (fun _ ↦ J) J A (fun _ ↦ hJ) hJ (structuresConverge_const J)
    hA hdisc hsphere u hu

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- For a closed form, fixed-structure compactness reduces to all-order local jet
bounds at this structure alone. The existing closed-form extraction theorem supplies
the nonconstant `C¹` component, and minimal-area accounting supplies global convergence. -/
theorem fixedDiscSequentialCompactness_of_isClosed_and_local_jet_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hform.IsLagrangianEmbedding I' j)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Tames J)
    {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I (range j) J,
      v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J,
      (∃ x y, v.val x ≠ v.val y) → A < v.area form)
    (hjets : ∀ (u : ℕ → HolomorphicDisc I (range j) J)
      (v : HolomorphicDisc I (range j) J) (ρ : ℕ → DiscAutomorphism),
      (∀ n, (u n).val.area form = A) → v.val.area form = A →
      TendstoUniformlyOn (fun n ↦ (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc →
      ∀ (x : M) z, z ∈ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source →
        ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
          ‖iteratedFDerivWithin ℝ k
            (extChartAt I x ∘ (u n).val ∘ (ρ n).toFun) closedDisc y‖ ≤ B) :
    FixedDiscSequentialCompactness form (range j) J A := by
  intro u hu
  obtain ⟨σ, ρ, v, Z, hσ, hnc, -, hval, hder⟩ :=
    StableExtraction.exists_disc_C1_component_of_isClosed
      (J := fun _ : ℕ ↦ J) (J₀ := J) he he' hclosed hL
      (fun _ ↦ hJ) hJ (structuresConverge_const J) hA hdisc hsphere u hu
  obtain ⟨d, hdA, hwhole, hclass⟩ :=
    StableExtraction.exists_single_disc_stable_data_of_embedded_C1_limit
      (J := fun _ : ℕ ↦ J) (J₀ := J) he he' hL
      (fun _ ↦ hJ) hJ (structuresConverge_const J) hdisc u hu hσ ρ v Z hnc hval hder
  have hsmooth := higher_convergence_of_reparametrized_discs_of_local_bounds ρ hwhole
    (hjets (fun n ↦ u (σ n)) d ρ (fun n ↦ hu (σ n)) hdA hwhole)
  exact ⟨σ, d, hσ, hdA, ⟨ρ, hwhole, hsmooth⟩, hclass⟩

end FromVariableCompactness

/-- Fixed-structure extraction preserves a moving boundary mark and any fixed relative
class. This is the sequential compactness statement for the actual evaluation fibre. -/
theorem exists_marked_limit_of_fixedDiscSequentialCompactness
    {form : SmoothTwoForm I M} {L : Set M} {J : SmoothAlmostComplexStructure I M}
    {A : ℝ} (hcompact : FixedDiscSequentialCompactness form L J A)
    (u : ℕ → HolomorphicDisc I L J) (hu : ∀ n, (u n).val.area form = A)
    {B : DiscClass L} (hB : ∀ n, (u n).val.relClass = B)
    (z : ℕ → discBoundary) {p : L}
    (hp : Tendsto (fun n ↦ (u n).val (z n)) atTop (𝓝 (p : M))) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I L J) (w : discBoundary),
      StrictMono σ ∧ v.val.area form = A ∧ v.val.relClass = B ∧
        DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧ v.val.eval w = p := by
  obtain ⟨σ, v, hσ, hvA, hv, hvB⟩ := hcompact u hu
  have hvclass : v.val.relClass = B := by
    obtain ⟨n, hn⟩ := hvB.exists
    exact hn.symm.trans (hB (σ n))
  obtain ⟨ρ, hval, hder⟩ := hv
  let marks (n : ℕ) : ℂ := (ρ n).invFun (z (σ n))
  have hm (n : ℕ) : marks n ∈ discBoundary := (ρ n).boundary_inv (z (σ n)).property
  obtain ⟨w, hw, τ, hτ, hmark⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hm
  have hwD : w ∈ closedDisc := sphere_subset_closedBall hw
  have hmarkD : Tendsto (marks ∘ τ) atTop (𝓝[closedDisc] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hmark, Eventually.of_forall fun n ↦
      sphere_subset_closedBall (hm (τ n))⟩
  have hvalues := (hval.seq_tendstoUniformlyOn τ hτ.tendsto_atTop).tendsto_comp
    (v.val.smooth.continuousOn w hwD) hmarkD
  have heval : Tendsto (fun n ↦ (u (σ (τ n))).val (z (σ (τ n)))) atTop
      (𝓝 (v.val w)) := by
    convert hvalues using 1
    funext n
    exact congrArg (u (σ (τ n))).val ((ρ (τ n)).inverse.2
      (sphere_subset_closedBall (z (σ (τ n))).property)).symm
  have heq : v.val w = (p : M) := tendsto_nhds_unique heval
    (hp.comp (hσ.comp hτ).tendsto_atTop)
  exact ⟨σ ∘ τ, v, ⟨w, hw⟩, hσ.comp hτ, hvA, hvclass,
    (show DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val from
      ⟨ρ, hval, hder⟩).subseq hτ, Subtype.ext heq⟩

end JainFirst.Floer
