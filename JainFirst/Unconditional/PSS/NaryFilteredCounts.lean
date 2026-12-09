module

public import JainFirst.Unconditional.PSS.NaryInactiveCount
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! Energy is additive for actual block-split strips and is unchanged by
stationary insertion. Consequently the isolated product orbits in an energy
window are indexed by the complete isolated factor fibres in the same window.
Only these filtered fibres need to be finite. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology Classical

namespace JainFirst.Floer.SplitProduct

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- Isolated points of the full native strip quotient whose geometric energy
is at most the specified bound. Isolation is taken before restricting energy. -/
abbrev FilteredIsolatedStrip (B : ℝ) (x y : HamiltonianChord D L₀ L₁) :=
  {q : IsolatedStrip x y // q.val.energy ≤ B}

end JainFirst.Floer.SplitProduct

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {κ : V → Type} [∀ v, Fintype (κ v)]
  {Δ : Type} [Fintype Δ] (ι : (Σ v, κ v) ≃ Δ)
  (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) =
    c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x)
    (v : V) (i : κ v), P.complexStructure.tangentEndomorphism (t, x) w (ι ⟨v, i⟩) =
      (A v).complexStructure.tangentEndomorphism (t, blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v, j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁
local notation "bS" => blockStrip ι A P hH hJ hL₀ hL₁
local notation "aS" => assembleStrip ι A P hH hJ hL₀ hL₁

/-- The geometric energy of a block-split strip is the sum of the actual
geometric energies of its block restrictions. -/
theorem strip_energy_eq_sum_blocks (u : Strip P x y) :
    u.energy = ∑ v, (bS v u).energy := by
  unfold Strip.energy
  calc
    (∫ z in openStrip, stripDensity P u.map z) =
        ∫ z in openStrip, ∑ v, stripDensity (A v) (bS v u).map z := by
      apply integral_congr_ae
      filter_upwards [openStrip_ae] with z hz
      exact stripDensity_blocks ι A P hH u.smooth hz
    _ = _ := integral_finsetSum Finset.univ fun v _ ↦ (bS v u).finiteEnergy

/-- Assembly of actual factor strips adds their geometric energies. -/
theorem assembleStrip_energy (b : ∀ v, Strip (A v) (cr v x) (cr v y)) :
    (aS b).energy = ∑ v, (b v).energy := by
  rw [strip_energy_eq_sum_blocks ι A P hH hJ hL₀ hL₁]
  simp only [blockStrip_assembleStrip]

/-- Each actual factor has energy at most that of the whole strip. -/
theorem blockStrip_energy_le (v : V) (u : Strip P x y) :
    (bS v u).energy ≤ u.energy := by
  rw [strip_energy_eq_sum_blocks ι A P hH hJ hL₀ hL₁]
  exact Finset.single_le_sum (fun w _ ↦ (bS w u).energy_nonneg) (Finset.mem_univ v)

/-- A stationary strip between equal endpoints contributes no energy. -/
theorem stationaryStripOfEq_energy {κ' : Type} [Fintype κ']
    {B : StripData (sphereProductForm κ')}
    {K₀ K₁ : Set (κ' → UnitSphere)}
    {a b : HamiltonianChord B K₀ K₁} (h : a = b) :
    (stationaryStripOfEq h).energy = 0 := by
  subst h
  change (chordStationaryStrip B a).energy = 0
  exact chordStationaryStrip_energy B a

section Insertion

variable (v : V) (h : ∀ w, w ≠ v →
  chordRestrict ι A P hH hL₀ hL₁ w x = chordRestrict ι A P hH hL₀ hL₁ w y)

/-- Insertion into one factor preserves geometric energy exactly. -/
theorem insertRep_energy
    (s : {s : Strip (A v) (cr v x) (cr v y) // s.Nonstationary}) :
    (insertRep ι A P hH hJ hL₀ hL₁ v h s).val.energy = s.val.energy := by
  change (aS (insertFamily ι A P hH hL₀ hL₁ v h s.val)).energy = s.val.energy
  rw [assembleStrip_energy ι A P hH hJ hL₀ hL₁]
  rw [Finset.sum_eq_single v]
  · rw [insertFamily_self]
  · intro w _ hw
    rw [insertFamily_ne ι A P hH hL₀ hL₁ v h s.val hw,
      stationaryStripOfEq_energy]
  · simp

/-- The actual map of native translation quotients preserves energy. -/
theorem insertModuli_energy (q : StripModuli (cr v x) (cr v y)) :
    (insertModuli ι A P hH hJ hL₀ hL₁ v h q).energy = q.energy := by
  induction q using Quotient.inductionOn with
  | h s => exact insertRep_energy ι A P hH hJ hL₀ hL₁ v h s

/-- The isolated insertion has the same energy as its moving factor. -/
theorem insertIsolatedOfInactive_energy
    (ho : inactiveOpen ι A P hH hL₀ hL₁ v h)
    (q : IsolatedStrip (cr v x) (cr v y)) :
    (insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q).val.energy =
      q.val.energy :=
  insertModuli_energy ι A P hH hJ hL₀ hL₁ v h q.val

/-- Stationary insertion restricts to the same actual energy window. -/
def insertFilteredIsolatedOfInactive (B : ℝ)
    (ho : inactiveOpen ι A P hH hL₀ hL₁ v h)
    (q : FilteredIsolatedStrip B (cr v x) (cr v y)) :
    FilteredIsolatedStrip B x y :=
  ⟨insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q.val, by
    rw [insertIsolatedOfInactive_energy]
    exact q.property⟩

end Insertion

/-- The unique moving factor records the energy of an isolated product orbit. -/
theorem inactiveRigidToIsolated_energy
    (q : NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y)) :
    (inactiveRigidToIsolated ι A P hH hJ hL₀ hL₁ q).val.energy =
      q.2.2.2.val.energy := by
  rcases q with ⟨v, ⟨h⟩, ⟨ho⟩, q⟩
  exact insertIsolatedOfInactive_energy ι A P hH hJ hL₀ hL₁ v h ho q

/-- The complete energy-filtered moving-factor fibre, together with the
endpoint conditions and openness of the fixed inactive stationary factors. -/
def NaryFilteredInactiveRigid (B : ℝ) : Type :=
  Σ v : V, Σ h : PLift (∀ w, w ≠ v → cr w x = cr w y),
    PLift (inactiveOpen ι A P hH hL₀ hL₁ v h.down) ×
      FilteredIsolatedStrip B (cr v x) (cr v y)

/-- Classification of actual isolated product orbits in an energy window.
It requires neither an index nor finiteness of any unfiltered moduli space. -/
def naryFilteredInactiveRigidEquiv (B : ℝ) :
    FilteredIsolatedStrip B x y ≃
      NaryFilteredInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) B := by
  let pack : NaryFilteredInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) B ≃
      {q : NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) //
        q.2.2.2.val.energy ≤ B} :=
    { toFun := fun ⟨v, h, ho, q⟩ ↦ ⟨⟨v, h, ho, q.val⟩, q.property⟩
      invFun := fun ⟨⟨v, h, ho, q⟩, hq⟩ ↦ ⟨v, h, ho, ⟨q, hq⟩⟩
      left_inv := by rintro ⟨v, h, ho, q, hq⟩; rfl
      right_inv := by rintro ⟨⟨v, h, ho, q⟩, hq⟩; rfl }
  exact (pack.trans ((narySplitInactiveRigidEquiv ι A P hH hJ hL₀ hL₁).symm.subtypeEquiv
    (fun q ↦ by
      change q.2.2.2.val.energy ≤ B ↔
        (inactiveRigidToIsolated ι A P hH hJ hL₀ hL₁ q).val.energy ≤ B
      rw [inactiveRigidToIsolated_energy]))).symm

theorem naryFilteredInactiveRigidEquiv_symm_apply (B : ℝ) (v : V)
    (h : ∀ w, w ≠ v → cr w x = cr w y)
    (ho : inactiveOpen ι A P hH hL₀ hL₁ v h)
    (q : FilteredIsolatedStrip B (cr v x) (cr v y)) :
    (naryFilteredInactiveRigidEquiv ι A P hH hJ hL₀ hL₁
      (x := x) (y := y) B).symm ⟨v, ⟨h⟩, ⟨ho⟩, q⟩ =
      insertFilteredIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h B ho q := rfl

include hJ in
/-- Finiteness of the actual local fibres in one energy window suffices for
finiteness of the actual isolated product fibre in that same window. -/
theorem finite_filteredIsolatedStrip_of_blocks (B : ℝ)
    (hfin : ∀ v, Finite (FilteredIsolatedStrip B (cr v x) (cr v y))) :
    Finite (FilteredIsolatedStrip B x y) := by
  let : ∀ v, Finite (FilteredIsolatedStrip B (cr v x) (cr v y)) := hfin
  let : Finite (NaryFilteredInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) B) := by
    unfold NaryFilteredInactiveRigid
    infer_instance
  exact Finite.of_equiv _ (naryFilteredInactiveRigidEquiv ι A P hH hJ hL₀ hL₁ B).symm

/-- Exact decomposition of a finite sum over the actual filtered product
fibre into complete filtered local fibres. -/
theorem sum_filteredIsolatedStrip_eq (B : ℝ) {k : Type} [AddCommMonoid k]
    [Fintype (FilteredIsolatedStrip B x y)]
    [∀ v, Fintype (FilteredIsolatedStrip B (cr v x) (cr v y))]
    (g : FilteredIsolatedStrip B x y → k) :
    ∑ q, g q = ∑ v, ∑ h : PLift (∀ w, w ≠ v → cr w x = cr w y),
      ∑ ho : PLift (inactiveOpen ι A P hH hL₀ hL₁ v h.down),
      ∑ q, g (insertFilteredIsolatedOfInactive ι A P hH hJ hL₀ hL₁
        v h.down B ho.down q) := by
  classical
  let : Fintype (NaryFilteredInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) B) := by
    unfold NaryFilteredInactiveRigid
    infer_instance
  rw [← (naryFilteredInactiveRigidEquiv ι A P hH hJ hL₀ hL₁ B).symm.sum_comp]
  simp only [NaryFilteredInactiveRigid, Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

/-- Vanishing of complete filtered local insertion sums gives vanishing of
the actual isolated product sum, without finiteness outside the energy window. -/
theorem sum_filteredIsolatedStrip_zero_of_inactive_sums
    (B : ℝ) {k : Type} [AddCommMonoid k]
    [Fintype (FilteredIsolatedStrip B x y)]
    [∀ v, Fintype (FilteredIsolatedStrip B (cr v x) (cr v y))]
    (g : FilteredIsolatedStrip B x y → k)
    (hzero : ∀ (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y)
      (ho : inactiveOpen ι A P hH hL₀ hL₁ v h),
      ∑ q, g (insertFilteredIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h B ho q) = 0) :
    ∑ q, g q = 0 := by
  rw [sum_filteredIsolatedStrip_eq ι A P hH hJ hL₀ hL₁]
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro h _
  apply Finset.sum_eq_zero
  intro ho _
  exact hzero v h.down ho.down

end JainFirst.Unconditional.PSS
