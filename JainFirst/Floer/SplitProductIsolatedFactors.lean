module

public import JainFirst.Floer.SplitProductRelativeTranslation
public import JainFirst.Floer.SplitProductTranslation
public import JainFirst.Floer.SplitProductClasses
public import JainFirst.Floer.HamiltonianStationaryStrip
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.Floer.Strip
import all JainFirst.Floer.HamiltonianStationaryStrip

/-! An isolated actual split strip has one moving factor and one stationary
factor, without assuming a Fredholm index formula. This is one direction of
the geometric rigid correspondence, not the converse or a count identity. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

section Stationarity

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {a a' : HamiltonianChord A L₀ L₁}

/-- The compactified chord ends identify longitudinal stationarity with
the actual Hamiltonian chord, even when that chord varies in time. -/
theorem stationaryStrip_iff_not_nonstationary (u : Strip A a a') :
    StationaryStrip A u ↔ ¬ u.Nonstationary := by
  constructor
  · intro hu
    rintro ⟨s, s', t, h⟩
    exact h ((hu (stripParameter s, t)).trans (hu (stripParameter s', t)).symm)
  · intro hu
    have he : u.map = chordStationaryMap A a := by
      apply compactStripMap_ext
      intro s t
      have h := u.stripMap_eq_chord_of_not_nonstationary hu false (s, (t : ℝ))
      have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
      change u.map (stripParameter s, chordParameter (t : ℝ)) = a.val (chordParameter (t : ℝ)) at h
      change u.map (stripParameter s, t) = a.val t
      simpa only [ht] using h
    intro z
    rw [he]
    rfl

end Stationarity

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {x y : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)}

/-- Isolation in the genuine native translation quotient forces exactly
one factor to move. This uses the actual relative-shift family. -/
theorem isolated_strip_one_stationary_factor (u : Strip P x y) (hu : u.Nonstationary)
    (hiso : IsOpen ({JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} :
      Set (StripModuli x y))) :
    ((stripFst A B P hAform hBform hH hJ u).Nonstationary ∧
        StationaryStrip B (stripSnd A B P hAform hBform hH hJ u)) ∨
      (StationaryStrip A (stripFst A B P hAform hBform hH hJ u) ∧
        (stripSnd A B P hAform hBform hH hJ u).Nonstationary) := by
  classical
  by_cases hA : (stripFst A B P hAform hBform hH hJ u).Nonstationary
  · refine Or.inl ⟨hA, (stationaryStrip_iff_not_nonstationary B _).2 ?_⟩
    intro hB
    exact not_isolated_of_both_nonstationary A B P hAform hBform hH hJ u hB hu hA hiso
  · exact Or.inr ⟨(stationaryStrip_iff_not_nonstationary A _).2 hA,
      ((strip_nonstationary_iff_projections A B P hAform hBform hH hJ u).1 hu).resolve_left hA⟩

include hAform hBform hH hJ in
/-- One projected integral class of an isolated split strip is literally
zero, before any coefficient specialization or capping choices. -/
theorem isolated_strip_one_projected_class_zero (u : Strip P x y) (hu : u.Nonstationary)
    (hiso : IsOpen ({JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} :
      Set (StripModuli x y))) :
    stripClassFst L₀ L₁ K₀ K₁ u.polygonClass = 0 ∨
      stripClassSnd L₀ L₁ K₀ K₁ u.polygonClass = 0 := by
  rcases isolated_strip_one_stationary_factor A B P hAform hBform hH hJ u hu hiso with h | h
  · exact Or.inr (stripClassSnd_eq_zero_of_stationary A B P hAform hBform hH hJ u h.2)
  · exact Or.inl (stripClassFst_eq_zero_of_stationary A B P hAform hBform hH hJ u h.1)

end JainFirst.Floer.SplitProduct
