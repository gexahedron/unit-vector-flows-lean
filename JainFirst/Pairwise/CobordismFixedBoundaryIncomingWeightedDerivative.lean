module

public import JainFirst.Pairwise.CobordismFixedBoundaryFrozenJointDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingFrozenTimeTerm
public import JainFirst.Pairwise.NativeCylindricalDiagonalLowerRegion

/-! Equality of the actual weighted state operators at a graph-clear
same-crossing strip with the same original strip frame. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance incomingWeightedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "PairModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "CylModel" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) PairModel)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]


variable {W B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding (ModelWithCorners.prod CylModel I) 𝓘(ℝ, W) ∞ (CobordismFixedBoundaryAmbient N) W}
  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod CylModel I) ∞ N₀ (CobordismFixedBoundaryAmbient N)} {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod CylModel I) ∞ N₁ (CobordismFixedBoundaryAmbient N)}
  {form : SmoothTwoForm (ModelWithCorners.prod CylModel I) (CobordismFixedBoundaryAmbient N)} {A : StripData form} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × E)}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient N)} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "State" => StripW1p δ planes 4
variable {B : Λ → StripData form} {a₀ : Λ}
variable {paramSection : Λ → StripLp (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × E)) 4}
variable {paramDerivative : Λ →L[ℝ] StripLp (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × E)) 4}
variable {K : Set (ℝ × (CobordismFixedBoundaryAmbient N))} {margin : ℝ}
  (J : CobordismFixedBoundaryNormedJointSection u C B a₀ paramSection paramDerivative K margin)

/-- For a centre known to stay over one incoming crossing, exact
freezing on the crossing tube makes the two original weighted state
derivatives identical. No identification of vertical factors is used. -/
theorem stateFDeriv_eq_of_graphClear_crossing
    (a : Λ) {C₀ B₀' H₀' bw : ℝ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hBH : B₀' < H₀')
    (hFlat : ∀ x ≥ -C₀ - 1, σ x = -H₀')
    {c : ℂ} (hc : c.im = σ c.re) (hCentre : ∀ q, (u.map q).1.1 = c)
    (hHam : (B a).hamiltonian = (B a₀).hamiltonian)
    (hFreeze : ∀ q : ℝ × (CobordismFixedBoundaryAmbient N),
      q ∉ cobordismFixedBoundary_upperGraphClearWindow N C₀ B₀' H₀' bw →
      (B a).complexStructure.tangentEndomorphism q = (B a₀).complexStructure.tangentEndomorphism q) :
    fderiv ℝ (fun b : State ↦ J.sectionMap (b,a)) 0 = C.linearization := by
  obtain ⟨ε, hε, hTerm⟩ :=
    exists_cobordismFixedBoundary_frozenTimeTerm hσ hBH hFlat hc hHam hFreeze
  let U : Set (CobordismFixedBoundaryAmbient N) := (fun x : (CobordismFixedBoundaryAmbient N) ↦ x.1.1) ⁻¹' ball c ε
  have hU : IsOpen U := isOpen_ball.preimage (continuous_fst.comp continuous_fst)
  have hCentre' : ∀ q, C.S.map 0 q ∈ U := by
    intro q
    change (C.S.map 0 q).1.1 ∈ ball c ε
    rw [show C.S.map 0 = u.map from C.centre, hCentre q]
    exact mem_ball_self hε
  apply CobordismFixedBoundaryNormedJointSection.stateFDeriv_eq_of_eqOn_openTimeTerm u C J a hU hCentre'
  intro m z _ hz
  exact hTerm m z hz

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.stateFDeriv_eq_of_graphClear_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.stateFDeriv_eq_of_graphClear_crossing
