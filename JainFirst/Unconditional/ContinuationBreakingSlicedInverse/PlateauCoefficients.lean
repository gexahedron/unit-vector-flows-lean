module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
public import JainFirst.Analysis.SpatialCoefficientFirstJet

/-!
# Actual native coefficients on the retained continuation plateau

Exact continuation data at every target point identifies both native framed
coefficient functions with the endpoint-pair coefficient functions in the
same supplied tube, at every displacement. Their actual fibre derivatives
therefore agree. On a source neighbourhood, the joint principal derivative
agrees as well, giving the existing full four-term spatial first-jet formula.

The signed applications use only the original all-neck preglue certificate.
Its half-collar contains a neighbourhood of every point in the closed exterior
plateau, even at its boundary, at the literal retained start threshold.
The tube, its frame, trace planes and weight `δ` remain the supplied ones.
No component chart, regularity chart, operator inverse or new tube is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (T : SpatialStripTube I (M := M) δ planes)

/-- Equality of the actual native coefficient functions on the same tube.
The exact-data hypothesis holds at every target point, so this compares all
displacements, including the common zero branch outside the tube radius. -/
theorem continuation_coefficients_eq_pair_of_exact
    {S : Set ℝ} (h : K.ExactOnStripData P S)
    {z : Point} (hz : z.1 ∈ S) :
    T.continuationPrincipalInFrame K z = T.pairPrincipalInFrame P z ∧
      T.continuationZerothResidualInFrame K z = T.pairZerothResidualInFrame P z := by
  classical
  rcases z with ⟨s, t⟩
  have hH : (fun y ↦ K.hamiltonian ((s, t), y)) =
      (fun y ↦ P.hamiltonian (t, y)) :=
    funext fun y ↦ h.hamiltonian s hz t y
  constructor
  · funext x
    by_cases hx : x ∈ ball 0 T.radius
    · simp only [SpatialStripTube.continuationPrincipalInFrame,
        SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
      rw [h.complexStructure s hz t (T.tube ((s, t), x))]
    · simp only [SpatialStripTube.continuationPrincipalInFrame,
        SpatialStripTube.pairPrincipalInFrame, dite_eq_right hx]
  · funext x
    by_cases hx : x ∈ ball 0 T.radius
    · simp only [SpatialStripTube.continuationZerothResidualInFrame,
        SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx]
      rw [h.complexStructure s hz t (T.tube ((s, t), x)), hH]
    · simp only [SpatialStripTube.continuationZerothResidualInFrame,
        SpatialStripTube.pairZerothResidualInFrame, dite_eq_right hx]

/-- These are the true fibre `fderiv`s of the actual coefficient functions.
Function equality suffices; no replacement derivative or extra smoothness
certificate is assumed. -/
theorem continuation_fibreDerivatives_eq_pair_of_exact
    {S : Set ℝ} (h : K.ExactOnStripData P S)
    {z : Point} (hz : z.1 ∈ S) (x : E) :
    fderiv ℝ (T.continuationPrincipalInFrame K z) x =
        fderiv ℝ (T.pairPrincipalInFrame P z) x ∧
      fderiv ℝ (T.continuationZerothResidualInFrame K z) x =
        fderiv ℝ (T.pairZerothResidualInFrame P z) x := by
  obtain ⟨hG, hF⟩ := continuation_coefficients_eq_pair_of_exact T h (z := z) hz
  exact ⟨congrArg (fun f : E → E →L[ℝ] E ↦ fderiv ℝ f x) hG,
    congrArg (fun f : E → E ↦ fderiv ℝ f x) hF⟩

/-- A genuine source neighbourhood identifies the full existing first-jet
symbol, including the joint principal derivative and the zeroth coefficient's
fibre derivative, at arbitrary background displacement and transverse state.
In particular, no `dJ` term is dropped. -/
theorem continuation_firstJet_eq_pair_of_exact_neighborhood
    {S : Set ℝ} (h : K.ExactOnStripData P S)
    {z : Point} (hS : S ∈ 𝓝 z.1) (x tx : E) (j : E × E × E) :
    spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.continuationPrincipalInFrame K p.1 p.2)
        (fun p : Point × E ↦ T.continuationZerothResidualInFrame K p.1 p.2)
        z x tx j =
      spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.pairPrincipalInFrame P p.1 p.2)
        (fun p : Point × E ↦ T.pairZerothResidualInFrame P p.1 p.2)
        z x tx j := by
  have hSource : Continuous (fun p : Point × E ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hNear : ∀ᶠ p : Point × E in 𝓝 (z, x), p.1.1 ∈ S :=
    hSource.continuousAt.tendsto.eventually hS
  have hG :
      (fun p : Point × E ↦ T.continuationPrincipalInFrame K p.1 p.2) =ᶠ[𝓝 (z, x)]
        (fun p : Point × E ↦ T.pairPrincipalInFrame P p.1 p.2) := by
    filter_upwards [hNear] with p hp
    exact congrFun (continuation_coefficients_eq_pair_of_exact T h (z := p.1) hp).1 p.2
  obtain ⟨hPrincipal, hZeroth⟩ :=
    continuation_coefficients_eq_pair_of_exact T h (z := z) (mem_of_mem_nhds hS)
  simp only [spatialCoefficientFirstJet]
  rw [hPrincipal, hZeroth, hG.fderiv_eq (𝕜 := ℝ)]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L₀ L₁ : Set M} {lower upper : ChordInterval → Set M}

/-- The original negative preglue certificate supplies the exact coefficient
comparison throughout its exterior, at every displacement of the same tube. -/
theorem negative_retained_preglue_coefficients
    {input : C(ChordInterval, M)} {a b : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ a.val V}
    {w : ContinuationStrip K lower upper input a.val} {u : Strip P a b}
    {start : ℝ} (h : NegativeBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) {z : Point} (hz : z.1 ≤ -(R / 2) - 1) :
    T.continuationPrincipalInFrame K z = T.pairPrincipalInFrame P z ∧
      T.continuationZerothResidualInFrame K z = T.pairZerothResidualInFrame P z := by
  exact continuation_coefficients_eq_pair_of_exact T
    (negative_retained_preglue_plateau h R hR).1 (z := z) hz

/-- The corresponding positive exterior uses the same supplied tube and
the positive all-neck certificate, without an additional collar premise. -/
theorem positive_retained_preglue_coefficients
    {output : C(ChordInterval, M)} {a b : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ a.val V}
    {w : ContinuationStrip K lower upper a.val output} {u : Strip P b a}
    {start : ℝ} (h : PositiveBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) {z : Point} (hz : R / 2 + 1 ≤ z.1) :
    T.continuationPrincipalInFrame K z = T.pairPrincipalInFrame P z ∧
      T.continuationZerothResidualInFrame K z = T.pairZerothResidualInFrame P z := by
  exact continuation_coefficients_eq_pair_of_exact T
    (positive_retained_preglue_plateau h R hR).1 (z := z) hz

/-- The wider retained negative half-collar gives a source neighbourhood
even at the closed exterior boundary. Hence the full native first-jet symbol
equals the endpoint-pair symbol in this same tube at every displaced state. -/
theorem negative_retained_preglue_firstJet
    {input : C(ChordInterval, M)} {a b : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ a.val V}
    {w : ContinuationStrip K lower upper input a.val} {u : Strip P a b}
    {start : ℝ} (h : NegativeBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) {z : Point} (hz : z.1 ≤ -(R / 2) - 1)
    (x tx : E) (j : E × E × E) :
    spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.continuationPrincipalInFrame K p.1 p.2)
        (fun p : Point × E ↦ T.continuationZerothResidualInFrame K p.1 p.2)
        z x tx j =
      spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.pairPrincipalInFrame P p.1 p.2)
        (fun p : Point × E ↦ T.pairZerothResidualInFrame P p.1 p.2)
        z x tx j := by
  have hlt : z.1 < -(start / 2) + 1 := by linarith
  have hNear : Iic (-(start / 2) + 1) ∈ 𝓝 z.1 :=
    mem_of_superset (isOpen_Iio.mem_nhds hlt) (fun _ hs ↦ le_of_lt hs)
  exact continuation_firstJet_eq_pair_of_exact_neighborhood T
    (negative_retained_collar_data h).1 (z := z) hNear x tx j

/-- The positive retained half-collar similarly proves the full first-jet
identity on the entire closed positive exterior, at the original threshold. -/
theorem positive_retained_preglue_firstJet
    {output : C(ChordInterval, M)} {a b : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ a.val V}
    {w : ContinuationStrip K lower upper a.val output} {u : Strip P b a}
    {start : ℝ} (h : PositiveBreakingPreglueAt C w u start)
    (R : ℝ) (hR : start ≤ R) {z : Point} (hz : R / 2 + 1 ≤ z.1)
    (x tx : E) (j : E × E × E) :
    spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.continuationPrincipalInFrame K p.1 p.2)
        (fun p : Point × E ↦ T.continuationZerothResidualInFrame K p.1 p.2)
        z x tx j =
      spatialCoefficientFirstJet
        (fun p : Point × E ↦ T.pairPrincipalInFrame P p.1 p.2)
        (fun p : Point × E ↦ T.pairZerothResidualInFrame P p.1 p.2)
        z x tx j := by
  have hlt : start / 2 - 1 < z.1 := by linarith
  have hNear : Ici (start / 2 - 1) ∈ 𝓝 z.1 :=
    mem_of_superset (isOpen_Ioi.mem_nhds hlt) (fun _ hs ↦ le_of_lt hs)
  exact continuation_firstJet_eq_pair_of_exact_neighborhood T
    (positive_retained_collar_data h).1 (z := z) hNear x tx j

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
