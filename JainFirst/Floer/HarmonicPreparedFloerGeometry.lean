module

public import JainFirst.Floer.AffineHarmonicEndRadii
public import JainFirst.Floer.SinglePuncturePairStructures
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.StablePerturbationDescent
public import JainFirst.Floer.OneNodeHamiltonianModel
public import JainFirst.Floer.UnaryStripBoundaryLabels
public import JainFirst.Floer.V2.Perturbations
import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.SinglePuncturePairStructures

/-! A single harmonic base family, including one-punctured polygons and the actual pair strips. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice StableEndHamiltonians

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

/-- The base polygon on a literal stable normal representative uses every
ordered pair's actual Hamiltonian and compatible almost complex structure. -/
def harmonicPreparedNormalizedPolygonData {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (d : NormalizedDomain n) : PolygonData d.val form :=
  (harmonicAffineEndRadii d.val hn).polygonDataWithPairStructures (pathStripData P X) hJ

def harmonicPreparedStablePolygonData {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) : PolygonData d form :=
  descendStablePolygonData hn (harmonicPreparedNormalizedPolygonData P J hJ hn X) d

/-- A uniform selected family with actual one-ended and unary conventions. -/
def harmonicPreparedPolygonFamily :
    ∀ (n : ℕ) (_X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonData d form
  | 0, X, d => (stableRadialEnds d).singlePuncturePolygonData (P (X 0) (X 0)) hJ
  | 1, X, d => UnaryStrip.polygonData (P (X 0) (X 1)) d
  | n + 2, X, d => harmonicPreparedStablePolygonData P J hJ (by omega) X d

variable (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

/-- The selected base assignment retains the original pair data and chord
degrees and uses the explicit expansion of each chosen polygon. -/
def harmonicPreparedFloerGeometry : FloerGeometry (form := form) L where
  pairData := P
  polygonData := harmonicPreparedPolygonFamily P J hJ
  expand n X d := explicitPolygonExpansion (harmonicPreparedPolygonFamily P J hJ n X d)
  degree := degree

local notation "G" => harmonicPreparedFloerGeometry P J hJ degree

@[simp] theorem harmonicPreparedFloerGeometry_pairData :
    (G).pairData = P := by
  unfold harmonicPreparedFloerGeometry
  rfl

@[simp] theorem harmonicPreparedFloerGeometry_unary (X : Fin 2 → O) (d : PolygonDomain 1) :
    (G).polygonData 1 X d = UnaryStrip.polygonData (P (X 0) (X 1)) d := by
  unfold harmonicPreparedFloerGeometry harmonicPreparedPolygonFamily
  rfl

theorem harmonicPreparedFloerGeometry_stable {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) : (G).polygonData n X d = harmonicPreparedStablePolygonData P J hJ hn X d := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  · rfl

private theorem stripDataAtEnd_harmonicPrepared {n : ℕ} (X : Fin (n + 1) → O) :
    (G).stripDataAtEnd X = pathStripData P X := by
  unfold FloerGeometry.stripDataAtEnd pathStripData
  rw [harmonicPreparedFloerGeometry_pairData]

theorem harmonicPreparedFloerGeometry_matchesEnds : (G).MatchesEnds := by
  intro n X d i
  dsimp only
  intro p hp x
  rw [stripDataAtEnd_harmonicPrepared]
  rcases n with _ | n
  · have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    have hLast : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    have h := (stableRadialEnds d).singlePuncturePolygonData_matchesEnd (P (X 0) (X 0)) hJ hp x
    simpa only [harmonicPreparedFloerGeometry, harmonicPreparedPolygonFamily, pathStripData, Fin.cases_zero,
      PolygonData.hamiltonianForm_apply, eq_self, decide_true,hLast] using h
  · rcases n with _ | n
    · have h := UnaryStrip.polygonData_matchesEnds (P (X 0) (X 1)) d i hp x
      have hPair : pathStripData P X i = P (X 0) (X 1) := by fin_cases i <;> rfl
      have hPolygon : (G).polygonData (0 + 1) X d = UnaryStrip.polygonData (P (X 0) (X 1)) d :=
        harmonicPreparedFloerGeometry_unary P J hJ degree X d
      rw [hPolygon,hPair]
      exact h
    · let hn : 2 ≤ n + 1 + 1 := by omega
      rw [harmonicPreparedFloerGeometry_stable P J hJ degree hn]
      let a := stableNormalizedDomain hn d
      let R := harmonicAffineEndRadii a.val hn
      let F := harmonicPreparedNormalizedPolygonData P J hJ hn X
      have h := descendStablePolygonData_endChart_data hn F d i hp x
      have hEnd := R.polygonDataWithPairStructures_matchesEnds (pathStripData P X) hJ i hp x
      unfold harmonicPreparedStablePolygonData
      refine ⟨fun v ↦ ?_, ?_⟩
      · simpa only [PolygonData.hamiltonianForm_apply] using (h.1 v).trans (hEnd.1 v)
      · exact (congrArg (fun A : SmoothAlmostComplexStructure I M ↦ A.toEndomorphism x) h.2).trans hEnd.2

theorem harmonicPreparedFloerGeometry_zeroBoundaryPerturbation : (G).ZeroBoundaryPerturbation := by
  intro n X d i z hz x
  rcases n with _ | n
  · have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    exact StableEndHamiltonians.polygonData_zeroBoundary (stableRadialEnds d) (fun _ ↦ P (X 0) (X 0)) J hJ 0 hz x
  · rcases n with _ | n
    · rw [harmonicPreparedFloerGeometry_unary]
      exact UnaryStrip.polygonData_zeroBoundary (P (X 0) (X 1)) d i hz x
    · let hn : 2 ≤ n + 1 + 1 := by omega
      rw [harmonicPreparedFloerGeometry_stable P J hJ degree hn]
      apply descendStablePolygonData_zeroBoundary hn (harmonicPreparedNormalizedPolygonData P J hJ hn X) _ d i hz x
      intro a j w hw y
      exact (harmonicAffineEndRadii a.val hn).polygonDataWithPairStructures_zeroBoundary
        (pathStripData P X) hJ j hw y

theorem harmonicPreparedFloerGeometry_positiveAutEquivariance : Floer.V2.PositiveAutEquivariance (G) := by
  intro n X d e f hf z hz x
  rcases n with _ | n
  · rw [harmonicPreparedFloerGeometry_unary, harmonicPreparedFloerGeometry_unary]
    have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
    have hclosed : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    simpa only [fderivWithin_of_mem_nhds hclosed] using
      UnaryStrip.polygonData_automorphism (P (X 0) (X 1)) d e f hf hzS x
  · let hn : 2 ≤ n + 1 + 1 := by omega
    rw [harmonicPreparedFloerGeometry_stable P J hJ degree hn, harmonicPreparedFloerGeometry_stable P J hJ degree hn]
    exact descendStablePolygonData_equivariant_interior hn (harmonicPreparedNormalizedPolygonData P J hJ hn X)
      d e f hf hz x

theorem harmonicPreparedFloerGeometry_perturbationCore : Floer.V2.PerturbationCore (G) :=
  ⟨harmonicPreparedFloerGeometry_matchesEnds P J hJ degree,
    harmonicPreparedFloerGeometry_zeroBoundaryPerturbation P J hJ degree,
    harmonicPreparedFloerGeometry_positiveAutEquivariance P J hJ degree⟩

theorem harmonicPreparedFloerGeometry_stripEndGerm : Floer.V4.StripEndGermEquivariance (G) := by
  apply Floer.V4.stripEndGermEquivariance_of_unaryEndCharts
  intro X d i
  rw [harmonicPreparedFloerGeometry_unary,UnaryStrip.polygonData_endChart]

end JainFirst.NativeInterface.V2
