module

public import JainFirst.Floer.ConsecutiveBlockPolygonData
public import JainFirst.Floer.HarmonicPreparedFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockPolygonData
import all JainFirst.Floer.HarmonicPreparedFloerGeometry
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.PerturbationConditions

/-! One geometry selects the same full block construction at every stable arity. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

def blockNormalizedPolygonData {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (d : NormalizedDomain n) : PolygonData d.val form :=
  blockPolygonData P X hJ d.val hn

def blockStablePolygonData {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) : PolygonData d form :=
  descendStablePolygonData hn (blockNormalizedPolygonData P J hJ hn X) d

def blockPolygonFamily : ∀ n (_X : Fin (n + 1) → O) (d : PolygonDomain n), PolygonData d form
  | 0, X, d => harmonicPreparedPolygonFamily P J hJ 0 X d
  | 1, X, d => UnaryStrip.polygonData (P (X 0) (X 1)) d
  | n + 2, X, d => blockStablePolygonData P J hJ (by omega) X d

variable (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

/-- The common block choice on actual marked polygons and their explicit expansions. -/
def blockFloerGeometry : FloerGeometry (form := form) L where
  pairData := P
  polygonData := blockPolygonFamily P J hJ
  expand n X d := explicitPolygonExpansion (blockPolygonFamily P J hJ n X d)
  degree := degree

local notation "D" => blockFloerGeometry P J hJ degree
local notation "Base" => harmonicPreparedFloerGeometry P J hJ degree

@[simp] theorem blockFloerGeometry_pairData : (D).pairData = P := by
  unfold blockFloerGeometry
  rfl

@[simp] theorem blockFloerGeometry_zero (X : Fin 1 → O) (d : PolygonDomain 0) :
    (D).polygonData 0 X d = (Base).polygonData 0 X d := by
  unfold blockFloerGeometry harmonicPreparedFloerGeometry blockPolygonFamily
  rfl

@[simp] theorem blockFloerGeometry_unary (X : Fin 2 → O) (d : PolygonDomain 1) :
    (D).polygonData 1 X d = UnaryStrip.polygonData (P (X 0) (X 1)) d := by
  unfold blockFloerGeometry blockPolygonFamily
  rfl

theorem blockFloerGeometry_stable {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O) (d : PolygonDomain n) :
    (D).polygonData n X d = blockStablePolygonData P J hJ hn X d := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  · rfl

private theorem blockFloerGeometry_stripDataAtEnd {n : ℕ} (X : Fin (n + 1) → O) :
    (D).stripDataAtEnd X = pathStripData P X := by
  unfold FloerGeometry.stripDataAtEnd pathStripData
  rw [blockFloerGeometry_pairData]

theorem blockFloerGeometry_matchesEnds : (D).MatchesEnds := by
  intro n X d i
  dsimp only
  intro p hp x
  rcases n with _ | n
  · rw [blockFloerGeometry_zero]
    exact (harmonicPreparedFloerGeometry_matchesEnds P J hJ degree) 0 X d i p hp x
  · rcases n with _ | n
    · rw [blockFloerGeometry_unary,blockFloerGeometry_stripDataAtEnd]
      have hPair : pathStripData P X i = P (X 0) (X 1) := by fin_cases i <;> rfl
      rw [hPair]
      exact UnaryStrip.polygonData_matchesEnds (P (X 0) (X 1)) d i hp x
    · let hn : 2 ≤ n + 1 + 1 := by omega
      rw [blockFloerGeometry_stable P J hJ degree hn,blockFloerGeometry_stripDataAtEnd]
      let a := stableNormalizedDomain hn d
      let F := blockNormalizedPolygonData P J hJ hn X
      have h := descendStablePolygonData_endChart_data hn F d i hp x
      have hEnd := blockPolygonData_matchesEnds P X hJ a.val hn i hp x
      unfold blockStablePolygonData
      refine ⟨fun v ↦ ?_,?_⟩
      · simpa only [PolygonData.hamiltonianForm_apply] using (h.1 v).trans (hEnd.1 v)
      · exact (congrArg (fun S : SmoothAlmostComplexStructure I M ↦ S.toEndomorphism x) h.2).trans hEnd.2

theorem blockFloerGeometry_zeroBoundaryPerturbation : (D).ZeroBoundaryPerturbation := by
  intro n X d i z hz x
  rcases n with _ | n
  · rw [blockFloerGeometry_zero]
    exact (harmonicPreparedFloerGeometry_zeroBoundaryPerturbation P J hJ degree) 0 X d i z hz x
  · rcases n with _ | n
    · rw [blockFloerGeometry_unary]
      exact UnaryStrip.polygonData_zeroBoundary (P (X 0) (X 1)) d i hz x
    · let hn : 2 ≤ n + 1 + 1 := by omega
      rw [blockFloerGeometry_stable P J hJ degree hn]
      apply descendStablePolygonData_zeroBoundary hn (blockNormalizedPolygonData P J hJ hn X) _ d i hz x
      intro a j w hw y
      have hb : w ∈ discBoundary := by
        obtain ⟨θ,_,rfl⟩ := hw
        exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
      simpa only [blockNormalizedPolygonData,PolygonData.hamiltonianForm_apply] using
        blockPolygonData_zeroBoundary P X hJ a.val hn (a.val.side_subset_surface j hw) hb y

theorem blockFloerGeometry_positiveAutEquivariance : Floer.V2.PositiveAutEquivariance (D) := by
  intro n X d e f hf z hz x
  rcases n with _ | n
  · rw [blockFloerGeometry_unary,blockFloerGeometry_unary]
    have h := (harmonicPreparedFloerGeometry_positiveAutEquivariance P J hJ degree) 0 X d e f hf z hz x
    have hd : (Base).polygonData (0 + 1) X d = UnaryStrip.polygonData (P (X 0) (X 1)) d :=
      harmonicPreparedFloerGeometry_unary P J hJ degree X d
    have he : (Base).polygonData (0 + 1) X e = UnaryStrip.polygonData (P (X 0) (X 1)) e :=
      harmonicPreparedFloerGeometry_unary P J hJ degree X e
    rwa [hd,he] at h
  · let hn : 2 ≤ n + 1 + 1 := by omega
    rw [blockFloerGeometry_stable P J hJ degree hn,blockFloerGeometry_stable P J hJ degree hn]
    exact descendStablePolygonData_equivariant_interior hn (blockNormalizedPolygonData P J hJ hn X)
      d e f hf hz x

theorem blockFloerGeometry_perturbationCore : Floer.V2.PerturbationCore (D) :=
  ⟨blockFloerGeometry_matchesEnds P J hJ degree,blockFloerGeometry_zeroBoundaryPerturbation P J hJ degree,
    blockFloerGeometry_positiveAutEquivariance P J hJ degree⟩

theorem blockFloerGeometry_stripEndGerm : Floer.V4.StripEndGermEquivariance (D) := by
  apply Floer.V4.stripEndGermEquivariance_of_unaryEndCharts
  intro X d i
  rw [blockFloerGeometry_unary,UnaryStrip.polygonData_endChart]

end JainFirst.NativeInterface.V2
