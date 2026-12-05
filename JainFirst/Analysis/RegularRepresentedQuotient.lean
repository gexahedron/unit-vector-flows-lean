module

public import JainFirst.Analysis.RegularPhaseZeroCoordinates
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Transporting regional phase-zero coordinates through an open represented
carrier gives coordinates on the original quotient topology. -/

@[expose] public noncomputable section

open Function Set Topology
open scoped ContDiff

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y Q B : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Q] [TopologicalSpace B]

/-- A quotient chart with a smooth inverse representative satisfying the
supplied exact relation to the original quotient point. -/
structure RegularQuotientCoordinates (D : X →L[ℝ] Y) (centre : Q)
    (Represents : X → Q → Prop) where
  kernel_finite : FiniteDimensional ℝ D.ker
  chart : OpenPartialHomeomorph Q D.ker
  rep : D.ker → X
  centre_mem : centre ∈ chart.source
  centre_coordinate : chart centre = 0
  rep_zero : rep 0 = 0
  rep_smooth : ContDiffOn ℝ ∞ rep chart.target
  rep_derivative : HasStrictFDerivAt rep D.ker.subtypeL 0
  rep_spec : ∀ k ∈ chart.target, Represents (rep k) (chart.symm k)

/-- At every represented regular phase zero the native quotient inherits
an open chart with a smooth exact representative in the phase-zero level. -/
theorem exists_regularRepresentedQuotient
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hz : f 0 = 0}
    (R : RegularZeroCoordinates f D U hz)
    (lift : B → ↥{x | f x = 0}) (quotient : B → Q)
    (hLift : IsOpenEmbedding lift) (hQuot : IsOpenEmbedding quotient)
    (b₀ : B) (h₀ : lift b₀ = ⟨0, hz⟩) :
    ∃ (e : OpenPartialHomeomorph Q D.ker) (rep : D.ker → ↥{x | f x = 0}),
      quotient b₀ ∈ e.source ∧ e (quotient b₀) = 0 ∧ rep 0 = lift b₀ ∧
        ContDiffOn ℝ ∞ (fun k ↦ (rep k).val) e.target ∧
        HasStrictFDerivAt (fun k ↦ (rep k).val) D.ker.subtypeL 0 ∧
        ∀ k ∈ e.target, ∃ b, rep k = lift b ∧ e.symm k = quotient b := by
  let : Nonempty B := ⟨b₀⟩
  let L := hLift.toOpenPartialHomeomorph lift
  let P := hQuot.toOpenPartialHomeomorph quotient
  let e := P.symm.trans (L.trans R.chart)
  have hc : lift b₀ ∈ R.chart.source := by
    rw [h₀, R.chart_source]
    exact R.neighborhood_zero
  have hLs (b : B) : b ∈ L.source := by simp [L]
  have hPs (b : B) : b ∈ P.source := by simp [P]
  have hL (b : B) : L b = lift b := by simp [L]
  have hP (b : B) : P b = quotient b := by simp [P]
  have hmem : quotient b₀ ∈ e.source := by
    rw [← hP]
    change P b₀ ∈ P.target ∧ P.symm (P b₀) ∈ (L.trans R.chart).source
    rw [P.left_inv (hPs b₀)]
    refine ⟨P.map_source (hPs b₀),hLs b₀,?_⟩
    change L b₀ ∈ R.chart.source
    rwa [hL]
  refine ⟨e, R.chart.symm, hmem, ?_, R.inverse_origin.trans h₀.symm, ?_,
    R.inverse_derivative, ?_⟩
  · change R.chart (L (P.symm (quotient b₀))) = 0
    rw [← hP b₀, P.left_inv (hPs b₀), hL, h₀, R.chart_origin]
  · exact R.inverse_smooth.mono (fun k hk ↦ hk.1.1)
  · intro k hk
    have hr : R.chart.symm k ∈ L.target := hk.1.2
    let b := L.symm (R.chart.symm k)
    refine ⟨b, ?_, ?_⟩
    · rw [← hL b]
      exact (L.right_inv hr).symm
    · change P b = quotient b
      exact hP b

/-- Package the chart and its inverse readout in the original space. -/
theorem exists_regularRepresentedQuotientCoordinates
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hz : f 0 = 0}
    {centre : Q} {Represents : X → Q → Prop}
    (R : RegularZeroCoordinates f D U hz) (hFin : FiniteDimensional ℝ D.ker)
    (lift : B → ↥{x | f x = 0}) (quotient : B → Q)
    (hLift : IsOpenEmbedding lift) (hQuot : IsOpenEmbedding quotient)
    (b₀ : B) (h₀ : lift b₀ = ⟨0,hz⟩) (hq₀ : quotient b₀ = centre)
    (hRepresents : ∀ b, Represents (lift b).val (quotient b)) :
    Nonempty (RegularQuotientCoordinates D centre Represents) := by
  obtain ⟨e,rep,he,he₀,hr₀,hr,hDer,hRep⟩ :=
    exists_regularRepresentedQuotient R lift quotient hLift hQuot b₀ h₀
  refine ⟨⟨hFin,e,fun k ↦ (rep k).val,hq₀ ▸ he,hq₀ ▸ he₀,
    congrArg Subtype.val (hr₀.trans h₀),hr,hDer,?_⟩⟩
  intro k hk
  obtain ⟨b,hb,hqb⟩ := hRep k hk
  rw [hb,hqb]
  exact hRepresents b

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.exists_regularRepresentedQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_regularRepresentedQuotient


/-- info: 'JainFirst.Analysis.exists_regularRepresentedQuotientCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_regularRepresentedQuotientCoordinates
