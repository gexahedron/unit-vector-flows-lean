module

public import JainFirst.Pairwise.NativeHeightDegreeSupport
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.StripCompactnessDiscreteGap
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# A positive energy gap for every actual first-height strip

The four actual chords and the geometric same-endpoint period formula
place each strip energy in one affine lattice of spacing twice pi. Its
positive part has a positive lower bound. Taking the minimum over the
sixteen ordered endpoint pairs gives a gap for the entire native strip
carrier, without regularity, isolation or compactness assumptions.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The gap is fixed before the endpoints and actual strips. It uses the
original Hamiltonian energy and canonical geometric degree; no gap or
bounded-energy finiteness is supplied as a hypothesis. -/
theorem exists_nativeHeight_nonstationary_energy_gap
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ),
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true))
        (u : Strip D input output), u.Nonstationary → κ ≤ u.energy := by
  let e := (prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv
  have hperiod (i j : Bool × Bool) (u v : Strip D (e i) (e j)) :
      ∃ k : ℤ, u.energy - v.energy = (2 * Real.pi) * k := by
    exact ⟨nativePolygonTotalDegree u.polygonClass - nativePolygonTotalDegree v.polygonClass,
      nativeHeightStrip_energy_sub_eq_degree_sub ε D hH hε hπ u v⟩
  obtain ⟨κ, hκ, hGap⟩ :=
    exists_uniform_strip_energy_gap_of_discrete_periods e (by positivity : 0 < 2 * Real.pi) hperiod
  refine ⟨κ, hκ, ?_⟩
  intro input output u hu
  obtain ⟨i, rfl⟩ := e.surjective input
  obtain ⟨j, rfl⟩ := e.surjective output
  exact hGap i j u hu

/-- The same positive gap holds on the original entire translation quotient. -/
theorem exists_nativeHeight_moduli_energy_gap
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ),
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true))
        (q : StripModuli input output), κ ≤ q.energy := by
  obtain ⟨κ, hκ, hGap⟩ := exists_nativeHeight_nonstationary_energy_gap ε D hH hε hπ
  refine ⟨κ, hκ, fun input output q ↦ ?_⟩
  induction q using Quotient.inductionOn with
  | h u => exact hGap input output u.val u.property

end JainFirst.Pairwise.NativeTorusWeights

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- With the literal global trine/equator boundary notation, one positive
energy gap controls every nonstationary strip of the prescribed datum. -/
theorem exists_prescribedHeight_nonstationary_energy_gap
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ),
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary → κ ≤ u.energy := by
  obtain ⟨κ, hκ, hGap⟩ := exists_nativeHeight_nonstationary_energy_gap ε D hH hε hπ
  refine ⟨κ, hκ, fun input output u hu ↦ ?_⟩
  exact hGap (nativeLabelChord input) (nativeLabelChord output) (nativeLabelStrip u) hu

end JainFirst.Pairwise.TrineAmbient
