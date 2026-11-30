module

public import JainFirst.HigherJetAdaptedCharts
public import JainFirst.LagrangianBoundaryEnergy
import Mathlib.Topology.Separation.Regular

/-!
# A finite smooth atlas at a compact strip boundary label

The fixed boundary structure and the native embedded Lagrangian give smooth
adapted charts by HJ4. Compactness selects finitely many charts, each with an
open inner window and a compact outer window contained in its source. In each
of these genuine charts the existing energy comparison is available on the
image of the compact window. Repeated or intersecting labels can use separate
instances of this construction.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}

/-- A compact embedded Lagrangian has a finite smooth adapted boundary atlas
for its fixed tame structure, with compact outer windows and positive local
energy comparison constants. The finite cover is by the open inner windows. -/
theorem exists_finite_smooth_boundary_atlas
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hL : hω.IsLagrangianEmbedding I' j) :
    ∃ (t : Finset N)
      (ψ : N → PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞)
      (U K : N → Set M) (c C : N → ℝ),
      (range j ⊆ ⋃ p ∈ t, U p) ∧
      ∀ p, IsAdaptedChart (J₀.toContMDiff ⊤) (range j) (ψ p).toOpenPartialHomeomorph ∧
        j p ∈ U p ∧ IsOpen (U p) ∧ U p ⊆ K p ∧ IsCompact (K p) ∧
          K p ⊆ (ψ p).source ∧
        0 < c p ∧ 0 < C p ∧ ∀ z ∈ ψ p '' K p, ∀ v : F × F,
          c p * ‖v‖ ^ 2 ≤ boundaryChartForm form (ψ p) z
            ![v, J₀.chartPushforward (ψ p).toOpenPartialHomeomorph z v] ∧
          boundaryChartForm form (ψ p) z
            ![v, J₀.chartPushforward (ψ p).toOpenPartialHomeomorph z v] ≤
              C p * ‖v‖ ^ 2 := by
  classical
  have hchart (p : N) : ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞,
      IsAdaptedChart (J₀.toContMDiff ⊤) (range j) ψ.toOpenPartialHomeomorph ∧
        j p ∈ ψ.source := by
    have hconv (k : ℕ) (z : E) (hz : z ∈ (extChartAt I (j p)).target) :
        TendstoContDiffAt ℝ k (fun _ : ℕ ↦ J₀.inChart (j p))
          (J₀.inChart (j p)) atTop z :=
      (((J₀.contDiffOn_inChart (j p)).contDiffAt
        ((isOpen_extChartAt_target (j p)).mem_nhds hz)).of_le (by simp)).tendstoContDiffAt_const
    obtain ⟨ψ, _, _, _, had, hp, _⟩ :=
      HigherConvergence.exists_converging_smooth_adaptedCharts hL hJ₀ p hconv
    exact ⟨ψ, had, hp⟩
  choose ψ had hp using hchart
  have hwindows (p : N) : ∃ K : Set M,
      K ∈ 𝓝 (j p) ∧ IsClosed K ∧ K ⊆ (ψ p).source :=
    exists_mem_nhds_isClosed_subset ((ψ p).open_source.mem_nhds (hp p))
  choose K hKn hKcl hKψ using hwindows
  let U (p : N) : Set M := interior (K p)
  have hpU (p : N) : j p ∈ U p := mem_interior_iff_mem_nhds.2 (hKn p)
  have hK (p : N) : IsCompact (K p) := (hKcl p).isCompact
  have himage (p : N) : IsCompact (ψ p '' K p) :=
    (hK p).image_of_continuousOn
      ((ψ p).toOpenPartialHomeomorph.continuousOn.mono (hKψ p))
  have henergy (p : N) := exists_boundaryChart_energy_bounds hJ₀ (ψ p)
    (himage p) (image_subset_iff.2 fun _ hx ↦ (ψ p).map_source (hKψ p hx))
  choose c C hc hC henergy using henergy
  have hcover : range j ⊆ ⋃ p, U p := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.2 ⟨p, hpU p⟩
  obtain ⟨t, ht⟩ := (isCompact_range hL.isImmersion.contMDiff.continuous).elim_finite_subcover
    U (fun _ ↦ isOpen_interior) hcover
  exact ⟨t, ψ, U, K, c, C, ht, fun p ↦
    ⟨had p, hpU p, isOpen_interior, interior_subset, hK p, hKψ p, hc p, hC p, henergy p⟩⟩

end JainFirst.StripCompactness
