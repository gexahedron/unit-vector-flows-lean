module

public import JainFirst.Pairwise.TrineNativeAreaRestrictions
public import JainFirst.Pairwise.NativeCoefficientGauge
public import JainFirst.Pairwise.TrineContinuationClassArea
public import JainFirst.Pairwise.ContinuationNativeClassBoundary
public import JainFirst.StripCompactnessStripClassesCore
public import JainFirst.StripCompactnessEnergy
import all JainFirst.StripCompactnessMonotonePeriods

/-!
# Integral area periods and the first native energy window

Every closed labelled class of the actual trine pair has area in `2πℤ`.
Consequently finite-energy strips with common constant ends have congruent
energies modulo `2π`; the same statement holds when their almost-complex data
change with the Hamiltonian fixed. Energies in the half-open interval `[0,2π)`
are therefore uniquely determined by the ends. No Fredholm-index comparison
is used in these statements.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "P" => PolygonClass (TopCat.of TrineProduct) (stripLabels globalTrine globalEquators)

/-- Equal labelled boundary chains imply an integral `2π` area difference. -/
theorem trineNativeClassArea_period_of_boundary_eq {a b : P}
    (hboundary : PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) a =
      PolygonClass.boundary (X := TopCat.of TrineProduct)
        (stripLabels globalTrine globalEquators) b) :
    ∃ k : ℤ, trineNativeClassArea a - trineNativeClassArea b = (2 * Real.pi) * k :=
  StripCompactness.exists_int_period_of_boundary_eq
    (X := TopCat.of TrineProduct)
    (stripLabels globalTrine globalEquators) false
    NativeTorusWeights.nativeAmbient_chains_exact_one trineNativeClassArea.toAddMonoidHom
    (2 * Real.pi) trineNativeClassArea_disc_period hboundary

/-- Every closed integral class on the literal native pair has an integral `2π` period. -/
theorem trineNativeClassArea_period_of_boundary_zero (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) a = 0) :
    ∃ k : ℤ, trineNativeClassArea a = (2 * Real.pi) * k := by
  simpa only [map_zero, sub_zero] using
    (trineNativeClassArea_period_of_boundary_eq (a := a) (b := 0) (by rw [map_zero]; exact ha))

/-- Ordinary strips with identical constant chords have energies congruent modulo `2π`. -/
theorem trineStrip_energy_sub_period {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u v : Strip D input output) {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    ∃ k : ℤ, u.energy - v.energy = (2 * Real.pi) * k := by
  obtain ⟨k, hk⟩ := trineNativeClassArea_period_of_boundary_eq (u.boundary_polygonClass_eq v)
  rw [trineNativeClassArea_eq_energy_sub_hamiltonian u hendMinus hendPlus,
    trineNativeClassArea_eq_energy_sub_hamiltonian v hendMinus hendPlus] at hk
  exact ⟨k, by linarith⟩

private theorem strip_boundary_eq_of_chord_eq {D D' : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {input' output' : HamiltonianChord D' globalTrine globalEquators}
    (u : Strip D input output) (v : Strip D' input' output')
    (hi : input.val = input'.val) (ho : output.val = output'.val) :
    PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) u.polygonClass =
      PolygonClass.boundary (X := TopCat.of TrineProduct)
        (stripLabels globalTrine globalEquators) v.polygonClass := by
  obtain ⟨input, hinput⟩ := input
  obtain ⟨output, houtput⟩ := output
  obtain ⟨input', hinput'⟩ := input'
  obtain ⟨output', houtput'⟩ := output'
  change input = input' at hi
  change output = output' at ho
  subst input'
  subst output'
  simpa only [Strip.toContinuation_polygonClass] using
    u.toContinuation.boundary_polygonClass_eq v.toContinuation

/-- The ordinary energy congruence persists under arbitrary changes of almost-complex
data with the Hamiltonian and constant ends fixed. -/
theorem trineStrip_energy_sub_period_of_fixed_hamiltonian
    {D D' : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {input' output' : HamiltonianChord D' globalTrine globalEquators}
    (u : Strip D input output) (v : Strip D' input' output')
    (hH : ∀ t x, D.hamiltonian (t, x) = D'.hamiltonian (t, x))
    {xMinus xPlus : TrineProduct}
    (huMinus : ∀ t, output.val t = xMinus) (huPlus : ∀ t, input.val t = xPlus)
    (hvMinus : ∀ t, output'.val t = xMinus) (hvPlus : ∀ t, input'.val t = xPlus) :
    ∃ k : ℤ, u.energy - v.energy = (2 * Real.pi) * k := by
  have hi : input.val = input'.val := ContinuousMap.ext fun t ↦ (huPlus t).trans (hvPlus t).symm
  have ho : output.val = output'.val := ContinuousMap.ext fun t ↦ (huMinus t).trans (hvMinus t).symm
  have hInt : input.hamiltonianIntegral = input'.hamiltonianIntegral := by
    simp only [HamiltonianChord.hamiltonianIntegral, hH, hi]
  have hOut : output.hamiltonianIntegral = output'.hamiltonianIntegral := by
    simp only [HamiltonianChord.hamiltonianIntegral, hH, ho]
  obtain ⟨k, hk⟩ := trineNativeClassArea_period_of_boundary_eq
    (strip_boundary_eq_of_chord_eq u v hi ho)
  rw [trineNativeClassArea_eq_energy_sub_hamiltonian u huMinus huPlus,
    trineNativeClassArea_eq_energy_sub_hamiltonian v hvMinus hvPlus, hInt, hOut] at hk
  exact ⟨k, by linarith⟩

/-- A fixed-Hamiltonian continuation has the same energy congruence as any ordinary
reference strip with the same constant ends. The end data are cylindrical. -/
theorem trineContinuation_energy_sub_period
    {D : ContinuationData trineProductForm} {D₀ : StripData trineProductForm}
    {K : ℝ → TrineProduct → ℝ}
    {input output : HamiltonianChord D₀ globalTrine globalEquators}
    (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators)
      input.val output.val)
    (v : Strip D₀ input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    (hH₀ : ∀ t x, D₀.hamiltonian (t, x) = K t x)
    (DMinus DPlus : StripData trineProductForm)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    ∃ k : ℤ, u.energy - v.energy = (2 * Real.pi) * k := by
  rw [trineContinuation_energy_sub_eq_referenceClassArea u v hH hH₀
    DMinus DPlus hdataMinus hdataPlus hendMinus hendPlus]
  exact trineNativeClassArea_period_of_boundary_zero _
    (u.boundary_polygonClass_sub_strip_eq_zero v)

private theorem eq_of_two_pi_period {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < 2 * Real.pi) (hb' : b < 2 * Real.pi)
    (hperiod : ∃ k : ℤ, a - b = (2 * Real.pi) * k) : a = b := by
  obtain ⟨k, hk⟩ := hperiod
  have hlo : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hhi : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa only [hk0, Int.cast_zero, mul_zero, sub_eq_zero] using hk

/-- The native energy below the first relative-disc period is fixed by the constant ends. -/
theorem trineStrip_energy_eq_of_lt_two_pi {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u v : Strip D input output) {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus)
    (hu : u.energy < 2 * Real.pi) (hv : v.energy < 2 * Real.pi) :
    u.energy = v.energy :=
  eq_of_two_pi_period u.energy_nonneg v.energy_nonneg hu hv
    (trineStrip_energy_sub_period u v hendMinus hendPlus)

/-- Every same-circle strip below the first relative-disc period has exactly the
displayed arc energy. This conclusion needs no index or regularity assumption. -/
theorem trineStrip_sameCircle_energy_eq {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (other : Bool)
    (u : Strip (globalData ε) (globalArcChord other ε true) (globalArcChord other ε false))
    (hu : u.energy < 2 * Real.pi) : u.energy = 2 * ε := by
  have h := trineStrip_energy_eq_of_lt_two_pi u (globalArcStrip other false ε hε)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hu (by rw [globalArcStrip_energy]; linarith)
  exact h.trans (globalArcStrip_energy other false ε hε)

/-- The same first-window conclusion holds for an ordinary strip with different
almost-complex data and the same Hamiltonian and actual arc endpoints. -/
theorem trineStrip_sameCircle_energy_eq_of_fixed_hamiltonian
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (other : Bool)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = (globalData ε).hamiltonian (t, x))
    (hendMinus : ∀ t, output.val t = globalArcEndPoint other false)
    (hendPlus : ∀ t, input.val t = globalArcEndPoint other true)
    (hu : u.energy < 2 * Real.pi) : u.energy = 2 * ε := by
  have hperiod := trineStrip_energy_sub_period_of_fixed_hamiltonian u
    (globalArcStrip other false ε hε) hH hendMinus hendPlus (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [globalArcStrip_energy] at hperiod
  exact eq_of_two_pi_period u.energy_nonneg (by positivity) hu (by linarith) hperiod

end JainFirst.Pairwise.TrineAmbient
