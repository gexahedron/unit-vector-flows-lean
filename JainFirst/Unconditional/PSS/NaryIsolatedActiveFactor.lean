module

public import JainFirst.Unconditional.PSS.NaryInactiveIsolation
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! Isolation of a specified product representative detects its actual
unique moving block. Unlike an abstract isolated-fibre equivalence, these
statements retain the original representative and every literal block strip.
They are suitable for evaluating a product derivative's sum of block indices.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {κ : V → Type} [∀ v, Fintype (κ v)]
  {Δ : Type} [Fintype Δ] (ι : (Σ v, κ v) ≃ Δ)
  (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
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

/-- The actual active block of a given isolated representative is itself an
isolated translation orbit. No stationary-isolation or index premise is used. -/
theorem active_isolated_of_isolated
    (u : {u : Strip P x y // u.Nonstationary}) (v : V)
    (hv : (bS v u.val).Nonstationary)
    (hq : IsOpen ({NativeInterface.V2.stripPoint P x y u} : Set (StripModuli x y))) :
    IsOpen (Set.singleton (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y)
      ⟨bS v u.val, hv⟩)) := by
  have hstatw : ∀ w, w ≠ v → StationaryStrip (A w) (bS w u.val) :=
    fun w hw ↦ inactive_stationary_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq hw
  have h : ∀ w, w ≠ v → cr w x = cr w y := fun w hw ↦
    (stationaryStrip_endpoints (A w) (bS w u.val) (hstatw w hw)).symm
  have hfam : insertFamily ι A P hH hL₀ hL₁ v h (bS v u.val) = fun w ↦ bS w u.val := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [insertFamily_self]
    · rw [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw]
      exact (eq_stationaryStripOfEq (h w hw) _ (hstatw w hw)).symm
  have himg : insertModuli ι A P hH hJ hL₀ hL₁ v h
      (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y) ⟨bS v u.val, hv⟩) =
      NativeInterface.V2.stripPoint P x y u := by
    change NativeInterface.V2.stripPoint P x y
      (insertRep ι A P hH hJ hL₀ hL₁ v h ⟨bS v u.val, hv⟩) = _
    congr 1
    apply Subtype.ext
    change aS (insertFamily ι A P hH hL₀ hL₁ v h (bS v u.val)) = u.val
    rw [hfam]
    exact assembleStrip_blockStrip ι A P hH hJ hL₀ hL₁ u.val
  exact ((isOpen_singleton_insertModuli_iff_inactive ι A P hH hJ hL₀ hL₁ v h
    (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y) ⟨bS v u.val, hv⟩)).1
      (by rwa [himg])).1

/-- Decompose the specified representative, keeping the actual isolated
active block and actual isolated stationary inactive strips. -/
theorem exists_isolated_active_factor
    (u : {u : Strip P x y // u.Nonstationary})
    (hq : IsOpen ({NativeInterface.V2.stripPoint P x y u} : Set (StripModuli x y))) :
    ∃ (v : V) (hv : (bS v u.val).Nonstationary),
      IsOpen (Set.singleton (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y)
        ⟨bS v u.val, hv⟩)) ∧
      ∀ w, w ≠ v → StationaryStrip (A w) (bS w u.val) ∧
        IsOpen ({bS w u.val} : Set (Strip (A w) (cr w x) (cr w y))) := by
  obtain ⟨v, hv⟩ := (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ u.val).1 u.property
  exact ⟨v, hv, active_isolated_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq,
    fun w hw ↦ ⟨inactive_stationary_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq hw,
      inactive_isOpen_singleton_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq hw⟩⟩

/-- Apply established isolated-moving and stationary local index laws to the
literal block index family of a specified isolated product representative. -/
theorem sum_block_indices_eq_one_of_isolated
    (u : {u : Strip P x y // u.Nonstationary})
    (hq : IsOpen ({NativeInterface.V2.stripPoint P x y u} : Set (StripModuli x y)))
    (index : V → ℤ)
    (hMoving : ∀ (v : V) (hv : (bS v u.val).Nonstationary),
      IsOpen (Set.singleton (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y)
        ⟨bS v u.val, hv⟩)) → index v = 1)
    (hStationary : ∀ v, StationaryStrip (A v) (bS v u.val) → index v = 0) :
    ∑ v, index v = 1 := by
  obtain ⟨v, hv, hIso, hInactive⟩ :=
    exists_isolated_active_factor ι A P hH hJ hL₀ hL₁ u hq
  rw [← hMoving v hv hIso]
  apply Finset.sum_eq_single v
  · intro w _ hw
    exact hStationary w (hInactive w hw).1
  · simp

end JainFirst.Unconditional.PSS

/-- info: 'JainFirst.Unconditional.PSS.active_isolated_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.active_isolated_of_isolated

/-- info: 'JainFirst.Unconditional.PSS.exists_isolated_active_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.exists_isolated_active_factor

/-- info: 'JainFirst.Unconditional.PSS.sum_block_indices_eq_one_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.sum_block_indices_eq_one_of_isolated
