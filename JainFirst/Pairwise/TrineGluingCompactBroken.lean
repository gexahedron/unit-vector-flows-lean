module

public import JainFirst.Pairwise.TrineHeightGluingConvergence
public import JainFirst.Pairwise.TrineHeightGluingClass
public import JainFirst.Pairwise.TrineSpatialGluingNativeIndex
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence

/-!
# Broken convergence of the original recovered correction maps

The literal retained correction maps converge to the two original strips
on all compact closed-strip windows. Their actual signed classes stabilize
to the original class sum; the first-height Hamiltonian energy identity
then gives exact energy addition. Thus any exact native recoveries satisfy
the existing strip-level broken convergence relation used by coverage.

The recovery strips remain explicit inputs. Neither a native recovery nor
a collar is constructed here, and the general polygon-building relation
`FullConverges` is not identified with the strip-level relation.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  (S : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S.chart S.planes)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ

/-- Along every cofinal neck family, exact native recoveries have the
sum of the original signed integral classes after one common threshold.
The correction packets and their literal physical maps are unchanged. -/
theorem TrineHeightIsolatedPairSplice.eventually_recovered_sequence_class_eq_add
    (hδ : 0 ≤ δ) {rate K ρ : ℝ}
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ι → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    ∀ᶠ n in p, (g n).polygonClass =
      L.representative.polygonClass + R.representative.polygonClass := by
  filter_upwards [hLength.eventually
    (S.eventually_polygonClass_eq_add_of_map_eq I hδ rate K ρ)] with n hn
  exact hn (C n) (g n) (hg n)

/-- Exact energy addition is derived from the actual original class sum
and the first-height Hamiltonian identity; it is not supplied as a
convergence or energy-budget hypothesis. -/
theorem TrineHeightIsolatedPairSplice.eventually_recovered_sequence_energy_eq_add
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t y, D.hamiltonian (t, y) = firstSphereHeightHamiltonian ε y)
    (hδ : 0 ≤ δ) {rate K ρ : ℝ}
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ι → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    ∀ᶠ n in p, (g n).energy = L.representative.energy + R.representative.energy := by
  filter_upwards [S.eventually_recovered_sequence_class_eq_add I hδ length hLength C g hg]
    with n hn
  exact trineHeight_energy_add_of_original_pair_class ε hε hπ hH L R (g n) hn

/-- The complete original physical energies converge to the sum of the
original two energies along every cofinal neck family of exact recoveries. -/
theorem TrineHeightIsolatedPairSplice.tendsto_recovered_sequence_energy_add
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t y, D.hamiltonian (t, y) = firstSphereHeightHamiltonian ε y)
    (hδ : 0 ≤ δ) {rate K ρ : ℝ}
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ι → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    Tendsto (fun n ↦ (g n).energy) p
      (𝓝 (L.representative.energy + R.representative.energy)) := by
  apply tendsto_const_nhds.congr'
  exact (S.eventually_recovered_sequence_energy_eq_add I ε hε hπ hH hδ
    length hLength C g hg).mono fun _ hn ↦ hn.symm

/-- The retained literal physical corrections, under exact native
recovery, satisfy the existing broken-strip convergence interface. Its
centres are zero and its separation parameters are the original neck
lengths. The energy clause is proved from class addition. -/
theorem TrineHeightIsolatedPairSplice.stripBrokenConverges_exact_recoveries
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t y, D.hamiltonian (t, y) = firstSphereHeightHamiltonian ε y)
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ℕ → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    Unconditional.Gluing.StripBrokenConverges D g L.representative R.representative := by
  refine ⟨fun _ ↦ 0, length, hLength, ?_,
    S.tendsto_recovered_sequence_energy_add I ε hε hπ hH hδ length hLength C g hg⟩
  intro Q hQ hQS
  obtain ⟨hLeft, hRight⟩ :=
    I.tendstoUniformlyOn_compact_shifted_physicalMaps hδ hRate length hLength C hQ hQS
  constructor
  · simpa only [hg, zero_sub, zero_add, sub_eq_add_neg, Prod.neg_mk, neg_zero] using hLeft
  · simpa only [hg, zero_add] using hRight

end JainFirst.Pairwise.TrineAmbient
