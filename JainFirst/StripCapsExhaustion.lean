module

public import JainFirst.StripCapsEnds
public import JainFirst.StripCapsSquare
import all JainFirst.StripCapsSquare

/-!
# Smooth capped squares exhausting a finite-energy strip

Choosing cutoffs in the two eventual end-cap regions gives a sequence of actual smooth
labelled squares. Their two individual cap areas have a difference tending to zero.
The identification of the joined-square integral with window area plus these cap areas, and
the labelled homotopy to the compactified strip, are not asserted here.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E F H H' M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Fin 2 → Set M} [∀ j, ChartedSpace H' (L j)]
  [∀ j, IsManifold I' ∞ (L j)] [∀ j, CompactSpace (L j)]

/-- A finite-energy smooth strip with compatible almost complex structure and transverse
compact embedded Lagrangian labels admits smooth capped labelled squares on exhausting
windows. Their maps are the explicit cap-window joins and the signed sum of the individual
cap areas tends to zero. This theorem does not yet identify the class of the joined squares. -/
theorem exists_smoothStripCapsSquares_of_finiteEnergy
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    (hL : ∀ j, hω.isNondegenerate.IsLagrangianEmbedding I' (Subtype.val : L j → M))
    (htrans : ∀ (p : L 0) (q : L 1), (p : M) = q →
      IsCompl (LinearMap.range (mfderiv I' I (Subtype.val : L 0 → M) p).toLinearMap)
        (LinearMap.range (mfderiv I' I (Subtype.val : L 1 → M) q).toLinearMap))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J u S)
    (hb₀ : ∀ s, u (s, 0) ∈ L 0) (hb₁ : ∀ s, u (s, 1) ∈ L 1)
    (hfin : stripMetricEnergy form J u ≠ ⊤) :
    ∃ xm ∈ L 0 ∩ L 1, ∃ xp ∈ L 0 ∩ L 1,
      ∃ (a b : ℕ → ℝ) (cm cp : ℝ → ℝ × ℝ → M)
        (W : ℕ → SmoothLabelledSquare I I' L xm xp),
        Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧ (∀ n, a n ≤ b n) ∧
        (∀ n, (W n).map = stripCapsJoin u (cm (a n)) (cp (b n)) (a n) (b n)) ∧
        Tendsto (fun n ↦
          (∫ z in unitSquare, planeAreaDensity form.val (cm (a n)) z) -
            ∫ z in unitSquare, planeAreaDensity form.val (cp (b n)) z) atTop (𝓝 0) := by
  have hb₀' : ∀ s, u (s, 0) ∈ range (Subtype.val : L 0 → M) :=
    fun s ↦ ⟨⟨u (s, 0), hb₀ s⟩, rfl⟩
  have hb₁' : ∀ s, u (s, 1) ∈ range (Subtype.val : L 1 → M) :=
    fun s ↦ ⟨⟨u (s, 1), hb₁ s⟩, rfl⟩
  obtain ⟨xm, hxm, xp, hxp, cm, cp, hm, hp, hlimm, hlimp⟩ :=
    exists_stripEndCaps_of_finiteEnergy hω hJ (hL 0) (hL 1) htrans hu hph hb₀' hb₁' hfin
  have hmem {j : Fin 2} {y : M} (hy : y ∈ range (Subtype.val : L j → M)) : y ∈ L j := by
    obtain ⟨z, hz⟩ := hy
    exact hz ▸ z.2
  obtain ⟨A, hA⟩ := eventually_atBot.mp hm
  obtain ⟨B, hB⟩ := eventually_atTop.mp hp
  let a : ℕ → ℝ := fun n ↦ min A 0 - n
  let b : ℕ → ℝ := fun n ↦ max B 0 + n
  have haA (n : ℕ) : a n ≤ A := by
    dsimp [a]
    linarith [min_le_left A 0, Nat.cast_nonneg (α := ℝ) n]
  have hbB (n : ℕ) : B ≤ b n := by
    dsimp [b]
    linarith [le_max_left B 0, Nat.cast_nonneg (α := ℝ) n]
  have ha : Tendsto a atTop atBot := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atBot.mpr fun r ↦ ?_
    filter_upwards [hnat.eventually (eventually_ge_atTop (min A 0 - r))] with n hn
    dsimp [a]
    linarith
  have hb : Tendsto b atTop atTop := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop.mpr fun r ↦ ?_
    filter_upwards [hnat.eventually (eventually_ge_atTop (r - max B 0))] with n hn
    dsimp [b]
    linarith
  let W : ℕ → SmoothLabelledSquare I I' L xm xp := fun n ↦
    smoothLabelledSquare_of_stripCaps (fun j ↦ (hL j).isSmoothEmbedding)
      hu (hA _ (haA n)).1 (hB _ (hbB n)).1 hb₀ hb₁
      (hA _ (haA n)).2.2.2.1 (hB _ (hbB n)).2.2.2.1
      (hA _ (haA n)).2.2.2.2.2 (hB _ (hbB n)).2.2.2.2.2
      (fun r ↦ hmem ((hA _ (haA n)).2.1 r))
      (fun r ↦ hmem ((hA _ (haA n)).2.2.1 r))
      (fun r ↦ hmem ((hB _ (hbB n)).2.1 r))
      (fun r ↦ hmem ((hB _ (hbB n)).2.2.1 r))
  refine ⟨xm, ⟨hmem hxm.1, hmem hxm.2⟩, xp, ⟨hmem hxp.1, hmem hxp.2⟩,
    a, b, cm, cp, W, ha, hb, ?_, fun _ ↦ rfl, ?_⟩
  · intro n
    dsimp [a, b]
    linarith [min_le_right A 0, le_max_right B 0, Nat.cast_nonneg (α := ℝ) n]
  · simpa only [sub_self, Function.comp_def] using (hlimm.comp ha).sub (hlimp.comp hb)

end JainFirst
