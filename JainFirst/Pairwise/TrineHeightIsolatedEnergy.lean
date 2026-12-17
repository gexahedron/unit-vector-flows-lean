module

public import JainFirst.Pairwise.TrineSpatialIsolatedIndex
public import JainFirst.Pairwise.TrineSpatialUniformRelativeIndex
public import JainFirst.Pairwise.NativeHeightDegreeSupport
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripTopologyCore

/-!
# One energy and one degree in each regular isolated height fibre

The relative integer index and the forward-slice index-one theorem apply
to the same actual spatial operators. Together they force equal energy
for isolated strips with the same ordered ends. The native area identity
then forces equality of the existing integer degrees. Thus bounded-energy
finiteness suffices for finiteness of the entire local fibre.

The remaining regularity hypothesis is stated on the physical completed
derivative at one fixed weight. The same chosen certified transport is
used for regularity, isolation and the relative index. No index-one or
energy identity is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure

variable {D : StripData trineProductForm}

/-- At any fixed actual Fredholm index, equal-ended strips have the same
energy. This also applies to the index-two families used for the boundary
identity, before passing to translation quotients. -/
theorem exists_prescribedHeight_uniform_sameIndex_energy_eq
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u v : Strip D input output)
        (T : StripProductTransport (trineSpatialIndexedMap u.map))
        (S : StripProductTransport (trineSpatialIndexedMap v.map)),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix) →
        ∀ n : ℤ, TrineSpatialSectionHasIndex u T δ n → TrineSpatialSectionHasIndex v S δ n →
          u.energy = v.energy := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_height_uniform_nativeRelativeIndex ε hε hπ hH hRound
  refine ⟨κ, hκ, fun δ hδ hδκ input output u v T S hT hS n hu hv ↦ ?_⟩
  obtain ⟨m, k, hm, hk, _, hEnergy⟩ := hRelative δ hδ hδκ input output u v T S hT hS
  have hmEq : m = n := TrineSpatialSectionHasIndex.unique u T hm hu
  have hkEq : k = n := TrineSpatialSectionHasIndex.unique v S hk hv
  rw [hmEq, hkEq, sub_self, Int.cast_zero, mul_zero] at hEnergy
  exact sub_eq_zero.mp hEnergy

/-- Regularity of each isolated orbit at a fixed weight, on one chosen
certified transport. The same transport is retained in every comparison. -/
def TrineHeightIsolatedRegularity (δ : ℝ) : Prop :=
  ∀ (input output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D input output) (hu : u.Nonstationary),
    IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
    ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
      TrineSpatialRegularity u T δ

/-- Choose the weight interval before the strips. At any one regular
weight in this interval, all isolated direct-height strips with the same
ordered ends have exactly the same physical energy. -/
theorem exists_prescribedHeight_uniform_isolated_energy_eq
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u v : Strip D input output) (hu : u.Nonstationary) (hv : v.Nonstationary),
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
        IsOpen ({stripPoint D input output ⟨v, hv⟩} : Set (Floer.StripModuli input output)) →
        u.energy = v.energy := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_height_uniform_nativeRelativeIndex ε hε hπ hH hRound
  obtain ⟨κ', hκ', hOne⟩ :=
    exists_prescribedHeight_uniform_spatialIndex_one_of_isolated ε hε hπ hH hRound
  refine ⟨min κ κ', lt_min hκ hκ', fun δ hδ hδmin hRegular input output u v hu hv hisoU hisoV ↦ ?_⟩
  have hδκ : δ < κ := hδmin.trans_le (min_le_left _ _)
  have hδκ' : δ < κ' := hδmin.trans_le (min_le_right _ _)
  obtain ⟨T, hT, hRegU⟩ := hRegular input output u hu hisoU
  obtain ⟨S, hS, hRegV⟩ := hRegular input output v hv hisoV
  obtain ⟨m, n, hm, hn, _, hEnergy⟩ := hRelative δ hδ hδκ input output u v T S hT hS
  have hmOne := hOne δ hδ hδκ' input output u hu T hT m hm hRegU hisoU
  have hnOne := hOne δ hδ hδκ' input output v hv S hS n hn hRegV hisoV
  rw [hmOne, hnOne, sub_self, Int.cast_zero, mul_zero] at hEnergy
  exact sub_eq_zero.mp hEnergy

/-- The conclusion concerns the entire isolated native orbit carrier,
without choosing a subset of index-one representatives. -/
theorem trineHeight_isolated_moduli_energy_eq_of_strip_energy_eq
    (hEnergy : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u v : Strip D input output) (hu : u.Nonstationary) (hv : v.Nonstationary),
      IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
      IsOpen ({stripPoint D input output ⟨v, hv⟩} : Set (Floer.StripModuli input output)) →
      u.energy = v.energy)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (q r : IsolatedStrip input output) : q.val.energy = r.val.energy := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  obtain ⟨v, hv⟩ := Quotient.exists_rep r.val
  have hq : IsOpen ({stripPoint D input output u} : Set (Floer.StripModuli input output)) := by
    change IsOpen ({(Quotient.mk _ u : Floer.StripModuli input output)} : Set _)
    rw [hu]
    exact q.property
  have hr : IsOpen ({stripPoint D input output v} : Set (Floer.StripModuli input output)) := by
    change IsOpen ({(Quotient.mk _ v : Floer.StripModuli input output)} : Set _)
    rw [hv]
    exact r.property
  rw [← hu, ← hv, StripModuli.energy_mk, StripModuli.energy_mk]
  exact hEnergy input output u.val v.val u.property v.property hq hr

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- Relabelling preserves equal energy on the actual isolated carrier. -/
theorem nativeHeightIsolated_energy_eq_of_global
    (hEnergy : ∀ (x y : HamiltonianChord D globalTrine globalEquators)
      (q r : IsolatedStrip x y), q.val.energy = r.val.energy)
    (q r : IsolatedStrip input output) : q.val.energy = r.val.energy := by
  obtain ⟨x, rfl⟩ := nativeLabelChordEquiv.surjective input
  obtain ⟨y, rfl⟩ := nativeLabelChordEquiv.surjective output
  let e := nativeLabelIsolatedHomeomorph (x := x) (y := y)
  obtain ⟨q', rfl⟩ := e.surjective q
  obtain ⟨r', rfl⟩ := e.surjective r
  change (nativeLabelModuli q'.val).energy = (nativeLabelModuli r'.val).energy
  rw [nativeLabelModuli_energy, nativeLabelModuli_energy]
  exact hEnergy x y q' r'

/-- Equal energy fixes the already chosen canonical integer exponent. -/
theorem nativeHeightIsolated_degree_eq_of_energy_eq
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (q r : IsolatedStrip input output) (hEnergy : q.val.energy = r.val.energy) :
    nativeIsolatedDegree q = nativeIsolatedDegree r := by
  have h := nativeHeightModuli_energy_sub_eq_degree_sub ε D hH hε hπ q.val r.val
  rw [hEnergy, sub_self] at h
  have he : ((nativeIsolatedDegree q - nativeIsolatedDegree r : ℤ) : ℝ) = 0 := by
    change 0 = (2 * Real.pi) * ((nativeIsolatedDegree q - nativeIsolatedDegree r : ℤ) : ℝ) at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hi : nativeIsolatedDegree q - nativeIsolatedDegree r = 0 := by exact_mod_cast he
  exact sub_eq_zero.mp hi

/-- A carrier whose energy is constant is contained in one fixed energy
window. Finiteness of that window therefore gives finiteness of the entire
carrier, including the empty case. -/
theorem nativeHeightIsolated_finite_of_constant_energy
    (hEnergy : ∀ q r : IsolatedStrip input output, q.val.energy = r.val.energy)
    (hfinite : ∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) :
    Finite (IsolatedStrip input output) := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    infer_instance
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    have hAll : {q : IsolatedStrip input output | q.val.energy ≤ q₀.val.energy} = Set.univ := by
      ext q
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (hEnergy q q₀).le
    have h := hfinite q₀.val.energy
    rw [hAll] at h
    exact Set.finite_univ_iff.mp h

/-- The native relative integer index reduces each regular first-height
fibre to one energy and one canonical degree. Only bounded-energy
finiteness remains to make the entire isolated fibre finite. -/
theorem exists_prescribedHeight_uniform_nativeIsolated_degree_and_finiteness
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧ nativeIsolatedDegree q = nativeIsolatedDegree r) ∧
        ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
          Finite (IsolatedStrip input output)) := by
  obtain ⟨κ, hκ, hEnergy⟩ :=
    exists_prescribedHeight_uniform_isolated_energy_eq ε hε hπ hH hRound
  refine ⟨κ, hκ, fun δ hδ hδκ hRegular input output ↦ ?_⟩
  have hGlobal (x y : HamiltonianChord D globalTrine globalEquators)
      (q r : IsolatedStrip x y) : q.val.energy = r.val.energy :=
    trineHeight_isolated_moduli_energy_eq_of_strip_energy_eq
      (hEnergy δ hδ hδκ hRegular) q r
  have hNative (q r : IsolatedStrip input output) : q.val.energy = r.val.energy :=
    nativeHeightIsolated_energy_eq_of_global hGlobal q r
  exact ⟨fun q r ↦ ⟨hNative q r,
      nativeHeightIsolated_degree_eq_of_energy_eq ε hε hπ hH q r (hNative q r)⟩,
    nativeHeightIsolated_finite_of_constant_energy hNative⟩

end JainFirst.Pairwise.NativeTorusWeights
