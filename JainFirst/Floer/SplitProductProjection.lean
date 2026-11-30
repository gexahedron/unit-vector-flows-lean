module

public import JainFirst.Floer.SplitProductStrips
public import JainFirst.Floer.StripDensityBeforeEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductStrips

/-! Projection and pairing give inverse maps between actual parametrized strips
for globally split data. Finite energy of each projection follows from positivity
and domination by the product density; it is not an extra assumption.
The translation quotient and the rigid index-one correspondence are separate steps. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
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

include hAform hBform hH hJ

/-- Both projections satisfy their actual perturbed Cauchy--Riemann equations. -/
theorem stripProjection_equations (u : Strip P x y) (z : ℝ × ℝ)
    (hz : z ∈ openStrip) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (ContinuousMap.fst.comp u.map)) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap (ContinuousMap.fst.comp u.map) z)
        (stripTimeDerivative A (ContinuousMap.fst.comp u.map) z) = 0) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J (stripMap (ContinuousMap.snd.comp u.map)) z (1, 0) +
      B.complexStructure.tangentEndomorphism (z.2, stripMap (ContinuousMap.snd.comp u.map) z)
        (stripTimeDerivative B (ContinuousMap.snd.comp u.map) z) = 0) := by
  exact (stripEquation_pair_iff A B P hAform hBform hH hJ
    (u := ContinuousMap.fst.comp u.map) (v := ContinuousMap.snd.comp u.map)
    (contMDiff_fst.comp_contMDiffOn u.smooth)
    (contMDiff_snd.comp_contMDiffOn u.smooth) hz).mp (u.equation z hz)

omit hJ in
/-- The actual product density is the sum of the two projection densities. -/
theorem stripDensity_projections (u : Strip P x y) (z : ℝ × ℝ)
    (hz : z ∈ openStrip) :
    stripDensity P u.map z = stripDensity A (ContinuousMap.fst.comp u.map) z +
      stripDensity B (ContinuousMap.snd.comp u.map) z := by
  exact stripDensity_pair A B P hAform hBform hH
    (u := ContinuousMap.fst.comp u.map) (v := ContinuousMap.snd.comp u.map)
    (contMDiff_fst.comp_contMDiffOn u.smooth)
    (contMDiff_snd.comp_contMDiffOn u.smooth) hz

/-- Each factor has finite energy because its nonnegative density is bounded by
the integrable density of the original product solution. -/
theorem stripProjection_finiteEnergy (u : Strip P x y) :
    IntegrableOn (stripDensity A (ContinuousMap.fst.comp u.map)) openStrip ∧
      IntegrableOn (stripDensity B (ContinuousMap.snd.comp u.map)) openStrip := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hEq := stripProjection_equations A B P hAform hBform hH hJ u
  have hnonnegA (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      0 ≤ stripDensity A (ContinuousMap.fst.comp u.map) z :=
    stripDensity_nonneg_of_equation A _ z (hEq z hz).1
  have hnonnegB (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      0 ≤ stripDensity B (ContinuousMap.snd.comp u.map) z :=
    stripDensity_nonneg_of_equation B _ z (hEq z hz).2
  have hcontA := stripDensity_continuousOn_of_equation A (ContinuousMap.fst.comp u.map)
    (contMDiff_fst.comp_contMDiffOn u.smooth) (fun z hz ↦ (hEq z hz).1)
  have hcontB := stripDensity_continuousOn_of_equation B (ContinuousMap.snd.comp u.map)
    (contMDiff_snd.comp_contMDiffOn u.smooth) (fun z hz ↦ (hEq z hz).2)
  constructor
  · refine u.finiteEnergy.mono_nonneg (hcontA.aestronglyMeasurable hopen.measurableSet)
      (ae_restrict_of_forall_mem hopen.measurableSet hnonnegA) ?_
    apply ae_restrict_of_forall_mem hopen.measurableSet
    intro z hz
    rw [stripDensity_projections A B P hAform hBform hH u z hz]
    exact le_add_of_nonneg_right (hnonnegB z hz)
  · refine u.finiteEnergy.mono_nonneg (hcontB.aestronglyMeasurable hopen.measurableSet)
      (ae_restrict_of_forall_mem hopen.measurableSet hnonnegB) ?_
    apply ae_restrict_of_forall_mem hopen.measurableSet
    intro z hz
    rw [stripDensity_projections A B P hAform hBform hH u z hz]
    exact le_add_of_nonneg_left (hnonnegA z hz)

/-- The first projection is an actual finite-energy strip with the projected chords. -/
def stripFst (u : Strip P x y) :
    Strip A (chordFst A B P hAform hBform hH x)
      (chordFst A B P hAform hBform hH y) where
  map := ContinuousMap.fst.comp u.map
  atOutput t := congrArg Prod.fst (u.atOutput t)
  atInput t := congrArg Prod.fst (u.atInput t)
  atLower s := (u.atLower s).1
  atUpper s := (u.atUpper s).1
  smooth := by
    change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Prod.fst ∘ stripMap u.map) closedStrip
    exact contMDiff_fst.comp_contMDiffOn u.smooth
  equation z hz := (stripProjection_equations A B P hAform hBform hH hJ u z hz).1
  finiteEnergy := (stripProjection_finiteEnergy A B P hAform hBform hH hJ u).1

/-- The second projection is an actual finite-energy strip with the projected chords. -/
def stripSnd (u : Strip P x y) :
    Strip B (chordSnd A B P hAform hBform hH x)
      (chordSnd A B P hAform hBform hH y) where
  map := ContinuousMap.snd.comp u.map
  atOutput t := congrArg Prod.snd (u.atOutput t)
  atInput t := congrArg Prod.snd (u.atInput t)
  atLower s := (u.atLower s).2
  atUpper s := (u.atUpper s).2
  smooth := by
    change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Prod.snd ∘ stripMap u.map) closedStrip
    exact contMDiff_snd.comp_contMDiffOn u.smooth
  equation z hz := (stripProjection_equations A B P hAform hBform hH hJ u z hz).2
  finiteEnergy := (stripProjection_finiteEnergy A B P hAform hBform hH hJ u).2

/-- The genuine parametrized solution equivalence for globally split data.
This uses the actual PDE, endpoint, boundary and energy conditions in `Strip`. -/
def stripEquiv : Strip P x y ≃
    Strip A (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y) ×
      Strip B (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y) where
  toFun u := (stripFst A B P hAform hBform hH hJ u, stripSnd A B P hAform hBform hH hJ u)
  invFun uv := stripPair A B P hAform hBform hH hJ uv.1 uv.2
  left_inv u := by cases u; rfl
  right_inv uv := by rcases uv with ⟨u, v⟩; cases u; cases v; rfl

/-- Projection preserves the decomposition of actual geometric energy. -/
theorem strip_energy_eq_projections (u : Strip P x y) :
    u.energy = (stripFst A B P hAform hBform hH hJ u).energy +
      (stripSnd A B P hAform hBform hH hJ u).energy := by
  exact stripPair_energy A B P hAform hBform hH hJ
    (stripFst A B P hAform hBform hH hJ u) (stripSnd A B P hAform hBform hH hJ u)

end JainFirst.Floer.SplitProduct
