module

public import JainFirst.NativeInterface.V2.StripSpaces
public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The centre offset of an actual geometric preglue

Local equality with its original stationary chord kills the original
residual in the exterior. Boundedness on the remaining compact rectangle
packages the exact centre representative in the native (L^4) target.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "S" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The native physical residual is local in the actual strip germ, including
the original Hamiltonian and original physical tangent. -/
theorem disc_face_stripResidual_eq_of_strip_germ
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} (A : StripData form)
    (m n : C(S, M)) {z : Point} (he : stripMap m =ᶠ[𝓝 z] stripMap n) :
    (stripResidual A m z : E) = (stripResidual A n z : E) := by
  let d (b : C(S, M)) : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap b) z
  let J (p : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, p)
  let X (p : M) : E := form.hamiltonianVectorField (fun q ↦ A.hamiltonian (z.2, q)) p
  have hd : d m = d n := by
    unfold d
    rw [he.mfderiv_eq (I := 𝓘(ℝ, Point)) (I' := I)]
    rfl
  change d m (1, 0) + J (stripMap m z) (d m (0, 1) - X (stripMap m z)) =
    d n (1, 0) + J (stripMap n z) (d n (0, 1) - X (stripMap n z))
  rw [hd, he.eq_of_nhds]

/-- At every open-strip point whose actual map germ is the original stationary
chord, the actual original residual is zero. -/
theorem disc_face_stripResidual_eq_zero_of_stationary_germ
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
    (x : HamiltonianChord A L₀ L₁) (m : C(S, M)) {z : Point} (hz : z ∈ Floer.openStrip)
    (he : stripMap m =ᶠ[𝓝 z] stripMap (chordStationaryMap A x)) :
    stripResidual A m z = 0 :=
  (disc_face_stripResidual_eq_of_strip_germ A m (chordStationaryMap A x) he).trans
    ((chordStationaryStrip A x).equation z hz)

/-- No bound on a different norm is needed: the actual continuous physical
coordinate representative is in the native strip target when it vanishes
off a compact strip region. -/
theorem exists_stripLp_of_continuous_eq_zero_outside_compact
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set Point} (hK : IsCompact K) {g : Point → E} (hg : Continuous g)
    (hzero : ∀ z ∈ Floer.openStrip, z ∉ K → g z = 0) :
    ∃ e : StripLp (E := E) 4, (e : Point → E) =ᵐ[μ] g := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hLb : MemLp (K.indicator fun _ ↦ max B 0) 4 μ :=
    memLp_indicator_const 4 hK.isClosed.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)
  have hG : MemLp g 4 μ := hLb.mono' hg.aestronglyMeasurable <| by
    filter_upwards [ae_restrict_mem ((isOpen_Ioo.preimage
      (continuous_snd : Continuous (Prod.snd : Point → ℝ))).measurableSet)] with z hz
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      exact (hB z hzK).trans (le_max_left _ _)
    · rw [indicator_of_notMem hzK, hzero z hz hzK, norm_zero]
  exact ⟨hG.toLp g, MemLp.coeFn_toLp hG⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.disc_face_stripResidual_eq_zero_of_stationary_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disc_face_stripResidual_eq_zero_of_stationary_germ

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_stripLp_of_continuous_eq_zero_outside_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_stripLp_of_continuous_eq_zero_outside_compact

end JainFirst.Unconditional.DiscNonlinear
