module

public import JainFirst.Floer.DiscAnalysis
public import JainFirst.CompactnessG3a
public import JainFirst.HolomorphicDiscEnergyGap

/-!
# The uniform disc energy gap

We prove `JainFirst.Floer.UniformDiscEnergyGap`. A converging sequence of structures is
extended to a family indexed by the one-point compactification of `ℕ`, with the limit at
infinity. Uniform convergence of all chart derivatives on compact subsets of the open chart
targets gives `C³` convergence at every point of each chart target, so the eventual gap
`JainFirst.exists_eventually_pos_disc_and_sphere_area_gap` applies on a tail of the sequence.
The finitely many remaining structures each have a positive gap by
`JainFirst.exists_pos_disc_area_gap`, and the minimum of these numbers is the uniform gap.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A sequence of structures together with its limit, indexed by the one-point compactification
of `ℕ`. -/
def structureFamily (J : ℕ → SmoothAlmostComplexStructure I M)
    (J₀ : SmoothAlmostComplexStructure I M) (p : OnePoint ℕ) :
    SmoothAlmostComplexStructure I M :=
  p.elim J₀ J

@[simp]
theorem structureFamily_infty (J : ℕ → SmoothAlmostComplexStructure I M)
    (J₀ : SmoothAlmostComplexStructure I M) : structureFamily J J₀ OnePoint.infty = J₀ :=
  rfl

@[simp]
theorem structureFamily_coe (J : ℕ → SmoothAlmostComplexStructure I M)
    (J₀ : SmoothAlmostComplexStructure I M) (m : ℕ) : structureFamily J J₀ m = J m :=
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Convergence in all chart derivatives on compact subsets gives `C³` convergence at every
point of a chart target, for the family indexed by the one-point compactification of `ℕ`. -/
theorem StructuresConverge.tendstoContDiffAt {J : ℕ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} (h : StructuresConverge J J₀) (n : ℕ) (x : M)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    TendstoContDiffAt ℝ n (fun p ↦ (structureFamily J J₀ p).inChart x) (J₀.inChart x)
      (𝓝 OnePoint.infty) z := by
  have hT : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hcont (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (J₀.inChart x)) (extChartAt I x).target :=
    ((J₀.contDiffOn_inChart x).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hT.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen k hT hy).symm
  -- Locally uniform convergence along the sequence.
  have hseq (k : ℕ) : TendstoLocallyUniformlyOn (fun m ↦ iteratedFDeriv ℝ k ((J m).inChart x))
      (iteratedFDeriv ℝ k (J₀.inChart x)) atTop (extChartAt I x).target := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hT]
    intro s hs hsc
    refine (h x s hsc hs k).congr ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun m y hy ↦ iteratedFDerivWithin_of_isOpen k hT (hs hy)
    · exact fun y hy ↦ iteratedFDerivWithin_of_isOpen k hT (hs hy)
  -- Locally uniform convergence along the neighbourhoods of infinity.
  have hfam (k : ℕ) : TendstoLocallyUniformlyOn
      (fun p ↦ iteratedFDeriv ℝ k ((structureFamily J J₀ p).inChart x))
      (iteratedFDeriv ℝ k (J₀.inChart x)) (𝓝 OnePoint.infty) (extChartAt I x).target := by
    intro u hu y hy
    obtain ⟨t, ht, hev⟩ := hseq k u hu y hy
    refine ⟨t, ht, ?_⟩
    rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, coclosedCompact_eq_cocompact,
      cocompact_eq_atTop, eventually_pure]
    exact ⟨hev, fun w _ ↦ refl_mem_uniformity hu⟩
  exact (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hT fun k _ ↦ hcont k).2
    (fun k _ ↦ hfam k) z hz

variable [CompactSpace M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The analytic hypotheses of the area gap theorems hold for a holomorphic disc of the
Floer interface: it is `C³` up to the boundary, solves the equation in the interior, has
boundary on the Lagrangian, and is nonconstant on the closed disc. -/
theorem HolomorphicDisc.le_area_of_gap {J : SmoothAlmostComplexStructure I M} {L : Set M} {ε : ℝ}
    (hgap : ∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) L →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z)
    (u : HolomorphicDisc I L J) (hu : u.val.Nonconstant) : ε ≤ u.val.area form := by
  refine hgap (u.val.smooth.of_le (by norm_num)) u.property u.val.boundary ?_
  rintro ⟨x, hx⟩
  obtain ⟨z, w, hzw⟩ := hu
  exact hzw ((hx z.property).trans (hx w.property).symm)

/-- **Uniform energy gap for discs.** For compatible structures converging in all chart
derivatives to a compatible limit, one positive number bounds below the area of every
nonconstant holomorphic disc with boundary on the Lagrangian, for every structure of the
sequence. -/
theorem uniformDiscEnergyGap_holds (hL : hform.IsLagrangianEmbedding I' j) :
    UniformDiscEnergyGap hL := by
  intro J J₀ hJ hJ₀ hconv
  let K := structureFamily J J₀
  have hK (p : OnePoint ℕ) : form.Tames (K p) := by
    cases p with
    | infty => exact hJ₀.tames
    | coe m => exact (hJ m).tames
  obtain ⟨ε, hε, hev⟩ := exists_eventually_pos_disc_and_sphere_area_gap (J := K) hK hL
    fun x z hz ↦ hconv.tendstoContDiffAt 3 x hz
  have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat id).1 continuous_id
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnat.eventually hev)
  choose δ hδ hgap using fun m : ℕ ↦ exists_pos_disc_area_gap (hJ m).tames hL
  let η : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun m _ ↦ hδ m
  refine ⟨min ε η, lt_min hε hη, fun m u hu ↦ ?_⟩
  rcases le_or_gt N m with hm | hm
  · exact (min_le_left _ _).trans (HolomorphicDisc.le_area_of_gap (hN m hm).1 u hu)
  · have hηm : η ≤ δ m :=
      Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_lt hm))
    exact (min_le_right _ _).trans (hηm.trans (HolomorphicDisc.le_area_of_gap (hgap m) u hu))

end JainFirst.Floer
