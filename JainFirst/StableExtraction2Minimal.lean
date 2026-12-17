module

public import JainFirst.StableExtraction2Area
public import JainFirst.StableExtractionFullArea
public import JainFirst.StableExtractionReparametrize
public import JainFirst.Floer.Cards.MinimalDiscCompactness
public import JainFirst.HigherConvergenceDisc
import Mathlib.Analysis.Complex.Convex

/-!
# Minimal-disc compactness from one nonconstant C¹ limit

The manifold area-convergence bridge removes the compact-subset area-convergence
hypothesis of the previous stable-extraction interface. A single nonconstant smooth
disc obtained after reparametrization suffices at the first positive area: its area
equals the entire sequence area, and uniform convergence, node oscillation and
eventual equality of relative classes follow from the proved full-area estimates.

The final compactness theorem still has two explicit open analytic premises:
existence of that nonconstant reparametrized C¹ limit, and local eventual bounds
for all canonical chart jets. It does not claim to prove bubble extraction.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- A nonconstant smooth disc limit with embedded local C¹ convergence has full
area, uniform convergence across all nodes, and the original relative class eventually.
Compact-subset area convergence is proved, rather than supplied as a premise. -/
theorem minimalDisc_limit_of_embedded_C1_convergence
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀)
    (u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n))
    (v : Floer.HolomorphicDisc I (range j) J₀) (Z : Finset ℂ) {A : ℝ}
    (hdisc : ∀ w : Floer.HolomorphicDisc I (range j) J₀,
      w.val.Nonconstant → A ≤ w.val.area form) (hv : v.val.Nonconstant)
    (hA : Tendsto (fun n ↦ (u n).val.area form) atTop (𝓝 A))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u n).val) (e ∘ v.val) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)))
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc)
      (fderivWithin ℝ (e ∘ v.val) (Floer.closedDisc \ (↑Z : Set ℂ))) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ))) :
    v.val.area form = A ∧
      TendstoUniformlyOn (fun n ↦ (u n).val) v.val atTop Floer.closedDisc ∧
      (∀ z ∈ Floer.closedDisc, ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop,
        ∀ x ∈ Floer.closedDisc ∩ ball z r, ∀ y ∈ Floer.closedDisc ∩ ball z r,
          dist ((u n).val x) ((u n).val y) < ε) ∧
      ∀ᶠ n in atTop, (u n).val.relClass = v.val.relClass := by
  have huniq : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  let T := Floer.closedDisc \ (↑Z : Set ℂ)
  have hT : UniqueDiffOn ℝ T := huniq.inter Z.finite_toSet.isClosed.isOpen_compl
  have hread (z : ℂ) (hz : z ∈ T) :
      boundaryAreaDensity form v.val T z =
        boundaryAreaDensity form v.val Floer.closedDisc z := by
    have hn := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2
    simp only [boundaryAreaDensity, show T = Floer.closedDisc ∩ (↑Z : Set ℂ)ᶜ from rfl,
      mfderivWithin_inter hn]
  apply minimalDisc_limit_of_local_area_convergence he he'.contMDiff hL hJ hJ₀
    hJlim u v Z hdisc hv hA hval
  intro K hK hKT
  have hlim := tendsto_setIntegral_areaDensity_of_embedded_C1 form he he' huniq hT sdiff_subset
    (fun n ↦ (u n).val.smooth.of_le (by simp))
    ((v.val.smooth.of_le (by simp)).mono sdiff_subset) hval hder hK hKT
  rwa [setIntegral_congr_fun hK.measurableSet (fun z hz ↦ hread z (hKT hz))] at hlim

/-- A reparametrized nonconstant C¹ limit already gives the singleton stable
extraction data required at the minimal area. Its node set can be empty because
the full-area theorem upgrades convergence on the entire closed disc. -/
theorem exists_single_disc_stable_data_of_embedded_C1_limit
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀) {A : ℝ}
    (hdisc : ∀ w : Floer.HolomorphicDisc I (range j) J₀,
      w.val.Nonconstant → A ≤ w.val.area form)
    (u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n))
    (hu : ∀ n, (u n).val.area form = A)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (ρ : ℕ → Floer.DiscAutomorphism)
    (v : Floer.HolomorphicDisc I (range j) J₀) (Z : Finset ℂ) (hv : v.val.Nonconstant)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u (σ n)).val ∘ (ρ n).toFun) (e ∘ v.val) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)))
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘ (ρ n).toFun) Floer.closedDisc)
      (fderivWithin ℝ (e ∘ v.val) (Floer.closedDisc \ (↑Z : Set ℂ))) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ))) :
    ∃ d : Floer.HolomorphicDisc I (range j) J₀,
      d.val.area form = A ∧
      TendstoUniformlyOn (fun n ↦ (u (σ n)).val ∘ (ρ n).toFun) d.val atTop Floer.closedDisc ∧
      ∀ᶠ n in atTop, (u (σ n)).val.relClass = d.val.relClass := by
  let w (n : ℕ) := (u (σ n)).reparametrize (ρ n)
  have hw (n : ℕ) : (w n).val.area form = A := by
    exact (Floer.Disc.area_precompose form (u (σ n)).val (ρ n)).trans (hu (σ n))
  have hJlim' : Floer.StructuresConverge (J ∘ σ) J₀ := by
    intro x S hS hS' k U hU
    exact hσ.tendsto_atTop.eventually (hJlim x S hS hS' k U hU)
  obtain ⟨harea, hwhole, -, -⟩ := minimalDisc_limit_of_embedded_C1_convergence
    he he' hL (fun n ↦ hJ (σ n)) hJ₀ hJlim' w v Z hdisc hv
    (by simpa only [hw] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ A) atTop (𝓝 A)))
    hval hder
  refine ⟨v, harea, hwhole, ?_⟩
  exact Floer.Disc.eventually_relClass_eq_of_uniform_reparametrizations
    hL.isSmoothEmbedding hwhole

/-- The exact `hextract` output of the frozen compactness reduction follows from
one nonconstant smooth embedded C¹ limit. There is one disc and no spheres; all
area and oscillation conclusions are proved from that local limit. -/
theorem stable_extraction_of_embedded_C1_limit
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀) {A : ℝ}
    (hdisc : ∀ w : Floer.HolomorphicDisc I (range j) J₀,
      w.val.Nonconstant → A ≤ w.val.area form)
    (u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n))
    (hu : ∀ n, (u n).val.area form = A)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (ρ : ℕ → Floer.DiscAutomorphism)
    (v : Floer.HolomorphicDisc I (range j) J₀) (Z : Finset ℂ) (hv : v.val.Nonconstant)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u (σ n)).val ∘ (ρ n).toFun) (e ∘ v.val) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)))
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘ (ρ n).toFun) Floer.closedDisc)
      (fderivWithin ℝ (e ∘ v.val) (Floer.closedDisc \ (↑Z : Set ℂ))) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ))) :
    ∃ (n k : ℕ) (τ : ℕ → ℕ) (d : Fin n → Floer.HolomorphicDisc I (range j) J₀)
      (s : Fin k → Floer.HolomorphicSphere J₀) (f : Fin n → ℕ → Floer.DiscAutomorphism)
      (P : Fin n → Finset ℂ),
      StrictMono τ ∧ (∀ i, ↑(P i) ⊆ Floer.closedDisc) ∧
      ((∑ i, (d i).val.area form) + ∑ l, (s l).area form = A) ∧
      (∀ i, TendstoLocallyUniformlyOn (fun m ↦ (u (τ m)).val ∘ (f i m).toFun)
        (d i).val atTop (Floer.closedDisc \ ↑(P i))) ∧
      (∀ i, (d i).val.area form = A → ∀ z ∈ P i, ∀ ε > 0, ∃ r > 0, ∀ᶠ m in atTop,
        ∀ x ∈ Floer.closedDisc ∩ ball z r, ∀ y ∈ Floer.closedDisc ∩ ball z r,
          dist ((u (τ m)).val ((f i m).toFun x))
            ((u (τ m)).val ((f i m).toFun y)) < ε) := by
  obtain ⟨d, harea, hwhole, -⟩ := exists_single_disc_stable_data_of_embedded_C1_limit
    he he' hL hJ hJ₀ hJlim hdisc u hu hσ ρ v Z hv hval hder
  refine ⟨1, 0, σ, fun _ ↦ d, Fin.elim0, fun _ ↦ ρ, fun _ ↦ ∅, hσ,
    by simp, by simp [harea], ?_, ?_⟩
  · intro i
    simpa using hwhole.tendstoLocallyUniformlyOn
  · intro i hi z hz
    simp at hz

end JainFirst.StableExtraction

namespace JainFirst.Floer

open JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- The frozen minimal-disc compactness card follows from nonconstant C¹ extraction
and local eventual bounds for canonical chart jets. These two analytic premises remain open;
no exact area sum, vanishing neck oscillation, or class-preservation premise is needed. -/
theorem MinimalDiscCompactness_of_C1_extraction_and_local_jet_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    (hcomponent : ∀ (J : ℕ → SmoothAlmostComplexStructure I M)
      (J₀ : SmoothAlmostComplexStructure I M) (A : ℝ),
      (∀ n, form.Compatible (J n)) → form.Compatible J₀ → StructuresConverge J J₀ → 0 < A →
      (∀ v : HolomorphicDisc I (range j) J₀, v.val.Nonconstant → A ≤ v.val.area form) →
      (∀ v : HolomorphicSphere J₀, (∃ x y, v.val x ≠ v.val y) → A < v.area form) →
      ∀ u : (n : ℕ) → HolomorphicDisc I (range j) (J n), (∀ n, (u n).val.area form = A) →
      ∃ (σ : ℕ → ℕ) (ρ : ℕ → DiscAutomorphism)
        (v : HolomorphicDisc I (range j) J₀) (Z : Finset ℂ),
        StrictMono σ ∧ v.val.Nonconstant ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val ∘ (ρ n).toFun)
          (e ∘ v.val) atTop (closedDisc \ (↑Z : Set ℂ)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘ (ρ n).toFun) closedDisc)
          (fderivWithin ℝ (e ∘ v.val) (closedDisc \ (↑Z : Set ℂ))) atTop
          (closedDisc \ (↑Z : Set ℂ)))
    (hjets : ∀ (J : ℕ → SmoothAlmostComplexStructure I M)
      (J₀ : SmoothAlmostComplexStructure I M),
      (∀ n, form.Compatible (J n)) → form.Compatible J₀ → StructuresConverge J J₀ →
      ∀ (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
        (v : HolomorphicDisc I (range j) J₀) (ρ : ℕ → DiscAutomorphism),
        TendstoUniformlyOn (fun n ↦ (u n).val ∘ (ρ n).toFun) v.val atTop closedDisc →
        ∀ (x : M) z, z ∈ closedDisc ∩ v.val ⁻¹' (extChartAt I x).source →
          ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ y ∈ closedDisc ∩ closedBall z r,
            ‖iteratedFDerivWithin ℝ k
              (extChartAt I x ∘ (u n).val ∘ (ρ n).toFun) closedDisc y‖ ≤ B) :
    MinimalDiscCompactness hL := by
  intro J J₀ A hJ hJ₀ hJlim hA hdisc hsphere u hu
  obtain ⟨σ, ρ, v, Z, hσ, hv, hval, hder⟩ :=
    hcomponent J J₀ A hJ hJ₀ hJlim hA hdisc hsphere u hu
  obtain ⟨d, harea, hwhole, hclass⟩ := exists_single_disc_stable_data_of_embedded_C1_limit
    he he' hL (fun n ↦ (hJ n).tames) hJ₀.tames hJlim hdisc u hu hσ ρ v Z hv hval hder
  have hJlim' : StructuresConverge (J ∘ σ) J₀ := by
    intro x S hS hS' k U hU
    exact hσ.tendsto_atTop.eventually (hJlim x S hS hS' k U hU)
  have hsmooth := higher_convergence_of_reparametrized_discs_of_local_bounds ρ hwhole
    (hjets (J ∘ σ) J₀ (fun n ↦ hJ (σ n)) hJ₀ hJlim' (fun n ↦ u (σ n)) d ρ hwhole)
  exact ⟨σ, d, hσ, harea, ⟨ρ, hwhole, hsmooth⟩, hclass⟩

end JainFirst.Floer
