module

public import JainFirst.Pairwise.TrineLowEnergyModuli
public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Pairwise.TrineReindexedEnergy
public import Mathlib.Algebra.Order.Field.Pi
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! The small-energy spectrum of a split trine product is determined by the
number of moving factors. Each moving factor has energy exactly `2 * ε`;
stationary factors have energy zero. In particular a nonstationary product
strip below `4 * ε` has exactly one moving factor, without an index argument. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology Classical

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

/-- The moving factors of an actual split product strip. -/
def activeBlocks (u : Strip P x y) : Finset V :=
  Finset.univ.filter fun v ↦ (bS v u).Nonstationary

@[simp] theorem mem_activeBlocks (u : Strip P x y) (v : V) :
    v ∈ activeBlocks ι A P hH hJ hL₀ hL₁ u ↔ (bS v u).Nonstationary := by
  simp [activeBlocks]

/-- A product strip is nonstationary precisely when it has a moving factor. -/
theorem activeBlocks_nonempty_iff (u : Strip P x y) :
    (activeBlocks ι A P hH hJ hL₀ hL₁ u).Nonempty ↔ u.Nonstationary := by
  simp only [Finset.nonempty_def, mem_activeBlocks]
  exact (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ u).symm

/-- A factor that is not moving is the stationary chord and has zero energy. -/
theorem energy_eq_zero_of_not_nonstationary {κ' : Type} [Fintype κ']
    {B : StripData (sphereProductForm κ')}
    {K₀ K₁ : Set (κ' → UnitSphere)}
    {a b : HamiltonianChord B K₀ K₁} (u : Strip B a b) (hu : ¬u.Nonstationary) :
    u.energy = 0 := by
  have hstat := (stationaryStrip_iff_not_nonstationary B u).2 hu
  have hab := (stationaryStrip_endpoints B u hstat).symm
  rw [eq_stationaryStripOfEq hab u hstat, stationaryStripOfEq_energy]

/-- If every moving factor has the same energy, the actual product energy
is that energy multiplied by the number of moving factors. -/
theorem strip_energy_eq_active_card_mul (u : Strip P x y) (e : ℝ)
    (he : ∀ v, (bS v u).Nonstationary → (bS v u).energy = e) :
    u.energy = ((activeBlocks ι A P hH hJ hL₀ hL₁ u).card : ℝ) * e := by
  rw [strip_energy_eq_sum_blocks ι A P hH hJ hL₀ hL₁]
  calc
    ∑ v, (bS v u).energy = ∑ v ∈ activeBlocks ι A P hH hJ hL₀ hL₁ u, e := by
      rw [activeBlocks, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs with hv
      · exact he v hv
      · exact energy_eq_zero_of_not_nonstationary _ hv
    _ = _ := by simp

/-- An energy gap below twice the positive factor energy forces exactly
one moving factor; no quotient-isolation or Fredholm-index premise is used. -/
theorem activeBlocks_card_eq_one_of_energy_lt_two (u : Strip P x y)
    (hu : u.Nonstationary) (e : ℝ) (he : 0 < e)
    (hfactor : ∀ v, (bS v u).Nonstationary → (bS v u).energy = e)
    (hE : u.energy < 2 * e) :
    (activeBlocks ι A P hH hJ hL₀ hL₁ u).card = 1 := by
  have hpos : 0 < (activeBlocks ι A P hH hJ hL₀ hL₁ u).card :=
    Finset.card_pos.mpr ((activeBlocks_nonempty_iff ι A P hH hJ hL₀ hL₁ u).2 hu)
  have hquant := strip_energy_eq_active_card_mul ι A P hH hJ hL₀ hL₁ u e hfactor
  have hlt : (activeBlocks ι A P hH hJ hL₀ hL₁ u).card < 2 := by
    by_contra hn
    have hn' : 2 ≤ (activeBlocks ι A P hH hJ hL₀ hL₁ u).card := by omega
    have hn'' : (2 : ℝ) ≤ ((activeBlocks ι A P hH hJ hL₀ hL₁ u).card : ℝ) :=
      by exact_mod_cast hn'
    nlinarith
  omega

end JainFirst.Unconditional.PSS

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights TrineReindex

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Every sufficiently small-energy nonstationary trine strip has energy
exactly `2 * ε`, including arbitrary actual chord endpoints. -/
theorem exists_scaledTrine_lowEnergy_energy
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.Nonstationary → u.energy ≤ C * ε → u.energy = 2 * ε := by
  obtain ⟨δ, hδ, hclass⟩ :=
    exists_scaledTrine_linearEnergy_arc_classification D hH hK hinter hJ C
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x y u hu hE
  obtain ⟨other, negative, a, ha⟩ := hclass ε hε x y u hu hE
  have he := nativeStrip_endpoints_of_arc_translate ε hε.1 u other negative a ha
  have hx : x = prescribedArcChord (D.scaleHamiltonian ε) ε
      (scaleHamiltonian_trine_hamiltonian D hH ε) other true :=
    Subtype.ext (ContinuousMap.ext he.1)
  have hy : y = prescribedArcChord (D.scaleHamiltonian ε) ε
      (scaleHamiltonian_trine_hamiltonian D hH ε) other false :=
    Subtype.ext (ContinuousMap.ext he.2)
  subst x
  subst y
  let arc := prescribedArcStrip (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε)
    (scaleHamiltonian_structure_on_intersection D ε hinter hJ) other negative hε.1
  exact (u.energy_eq_of_translation arc a ha).trans
    (prescribedArcStrip_energy (D.scaleHamiltonian ε) ε
      (scaleHamiltonian_trine_hamiltonian D hH ε)
      (scaleHamiltonian_structure_on_intersection D ε hinter hJ) other negative hε.1)

/-- The same energy conclusion for the exact retained native labels used by
the product coefficient construction. -/
theorem exists_scaledTrine_native_lowEnergy_energy
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε)
        (nativeLabels false) (nativeLabels true)) (u : Strip (D.scaleHamiltonian ε) x y),
        u.Nonstationary → u.energy ≤ C * ε → u.energy = 2 * ε := by
  rw [← globalTrine_eq_nativeLabels, ← globalEquators_eq_nativeLabels]
  exact exists_scaledTrine_lowEnergy_energy D hH hK hinter hJ C

/-- A finite family of prescribed trine data admits a common small scale
for the exact moving-factor energy statement. -/
theorem exists_scaledTrine_family_lowEnergy_energy {V : Type} [Fintype V]
    (D : V → StripData trineProductForm)
    (hH : ∀ v t p, (D v).hamiltonian (t,p) = globalHamiltonian 1 p)
    {K : V → Set TrineProduct} (hK : ∀ v, IsClosed (K v))
    (hinter : ∀ v, globalTrine ∩ globalEquators ⊆ interior (K v))
    (hJ : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K v, ∀ w : TangentSpace I₃ p,
      (D v).complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ v,
      ∀ (x y : HamiltonianChord ((D v).scaleHamiltonian ε)
        (nativeLabels false) (nativeLabels true)) (u : Strip ((D v).scaleHamiltonian ε) x y),
        u.Nonstationary → u.energy ≤ C * ε → u.energy = 2 * ε := by
  classical
  choose δ hδ henergy using fun v ↦
    exists_scaledTrine_native_lowEnergy_energy (D v) (hH v) (hK v) (hinter v) (hJ v) C
  obtain ⟨η, hη, hηδ⟩ :=
    Pi.exists_forall_pos_add_lt (x := fun _ : V ↦ (0 : ℝ)) hδ
  refine ⟨η, hη, ?_⟩
  intro ε hε v
  exact henergy v ε ⟨hε.1, hε.2.trans (by simpa only [zero_add] using hηδ v)⟩

section Product

open Unconditional.PSS

variable {V Δ : Type} [Fintype V] [DecidableEq V] [Fintype Δ]
  (ι : (Σ _ : V, Fin 3) ≃ Δ)
  (D : V → StripData trineProductForm)
  (hHlocal : ∀ v t p, (D v).hamiltonian (t,p) = globalHamiltonian 1 p)
  {K : V → Set TrineProduct} (hK : ∀ v, IsClosed (K v))
  (hinter : ∀ v, globalTrine ∩ globalEquators ⊆ interior (K v))
  (hJlocal : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K v, ∀ w : TangentSpace I₃ p,
    (D v).complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
  (P : ℝ → StripData (sphereProductForm Δ)) {c : ℝ → ℝ}
  (hH : ∀ ε t x, (P ε).hamiltonian (t,x) =
    c ε + ∑ v, (piData ((D v).scaleHamiltonian ε)).hamiltonian (t,blockRestrict ι v x))
  (hJ : ∀ ε (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x)
    (v : V) (i : Fin 3), (P ε).complexStructure.tangentEndomorphism (t,x) w (ι ⟨v,i⟩) =
      (piData ((D v).scaleHamiltonian ε)).complexStructure.tangentEndomorphism
        (t,blockRestrict ι v x) (fun j ↦ w (ι ⟨v,j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ piLabels false)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ piLabels true)

local notation "A" ε:max => fun v ↦ piData (StripData.scaleHamiltonian (D v) ε)
local notation "active" ε:max => activeBlocks ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁

include hHlocal hK hinter hJlocal in
/-- The actual spectrum in any linear energy window consists of integer
multiples of `2 * ε`, with multiplicity equal to the number of moving trine
factors. Below `4 * ε`, every nonstationary strip has exactly one such factor. -/
theorem exists_scaledTrine_product_energy_spectrum (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ (x y : HamiltonianChord (P ε) L₀ L₁) (u : Strip (P ε) x y),
        u.energy ≤ C * ε →
          u.energy = (((active ε) u).card : ℝ) * (2 * ε) ∧
            (u.Nonstationary → C < 4 → ((active ε) u).card = 1) := by
  obtain ⟨δ, hδ, henergy⟩ :=
    exists_scaledTrine_family_lowEnergy_energy D hHlocal hK hinter hJlocal C
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x y u hE
  have hfactor (v : V)
      (hv : (blockStrip ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁ v u).Nonstationary) :
      (blockStrip ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁ v u).energy = 2 * ε := by
    let s := blockStrip ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁ v u
    have hsE : s.energy ≤ C * ε :=
      (blockStrip_energy_le ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁ v u).trans hE
    have htE : (tupleStrip ((D v).scaleHamiltonian ε) s).energy ≤ C * ε := by
      rwa [tupleStrip_energy]
    have ht := henergy ε hε v _ _ (tupleStrip ((D v).scaleHamiltonian ε) s)
      ((tupleStrip_nonstationary_iff ((D v).scaleHamiltonian ε) s).2 hv) htE
    rwa [tupleStrip_energy] at ht
  refine ⟨strip_energy_eq_active_card_mul ι (A ε) (P ε) (hH ε) (hJ ε) hL₀ hL₁
    u (2 * ε) hfactor, ?_⟩
  intro hu hC
  apply activeBlocks_card_eq_one_of_energy_lt_two ι (A ε) (P ε) (hH ε) (hJ ε)
    hL₀ hL₁ u hu (2 * ε) (by linarith [hε.1]) hfactor
  exact hE.trans_lt (by nlinarith [hε.1])

end Product

end JainFirst.Pairwise.TrineAmbient
