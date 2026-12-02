module

public import JainFirst.Unconditional.PSS.NarySplitIsolated
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! Isolation of inactive stationary factors follows from isolation of a
product orbit. It need not be a separate analytic hypothesis for cancellation
of the product count. -/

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
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t,x) = c + ∑ v, (A v).hamiltonian (t,blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x)
    (v : V) (i : κ v), P.complexStructure.tangentEndomorphism (t,x) w (ι ⟨v,i⟩) =
      (A v).complexStructure.tangentEndomorphism (t,blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v,j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁
local notation "bS" => blockStrip ι A P hH hJ hL₀ hL₁
local notation "aS" => assembleStrip ι A P hH hJ hL₀ hL₁
local notation "Φ" => blockStripHomeomorph ι A P hH hJ hL₀ hL₁

/-- Every factor other than the unique moving factor is stationary in an
isolated product orbit. This uses only relative translation. -/
theorem inactive_stationary_of_isolated
    (u : {u : Strip P x y // u.Nonstationary}) (v : V)
    (hv : (bS v u.val).Nonstationary)
    (hq : IsOpen ({NativeInterface.V2.stripPoint P x y u} : Set (StripModuli x y)))
    {w : V} (hw : w ≠ v) : StationaryStrip (A w) (bS w u.val) := by
  refine (stationaryStrip_iff_not_nonstationary (A w) _).2 fun hn ↦ ?_
  exact not_isolated_of_two_active ι A P hH hJ hL₀ hL₁ u.val v hw hn u.property hv hq

/-- Isolation of a product orbit forces each inactive factor to be an open
point of its full strip space. No stationary-isolation assumption is used. -/
theorem inactive_isOpen_singleton_of_isolated
    (u : {u : Strip P x y // u.Nonstationary}) (v : V)
    (hv : (bS v u.val).Nonstationary)
    (hq : IsOpen ({NativeInterface.V2.stripPoint P x y u} : Set (StripModuli x y)))
    {w : V} (hw : w ≠ v) :
    IsOpen ({bS w u.val} : Set (Strip (A w) (cr w x) (cr w y))) := by
  let family (s : Strip (A w) (cr w x) (cr w y)) := update (fun z ↦ bS z u.val) w s
  have hfamily : Continuous family := continuous_const.update w continuous_id
  have hmove (s : Strip (A w) (cr w x) (cr w y)) : (aS (family s)).Nonstationary := by
    apply (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ _).2
    refine ⟨v, ?_⟩
    rw [blockStrip_assembleStrip]
    simpa only [family,update_of_ne hw.symm] using hv
  let rep (s : Strip (A w) (cr w x) (cr w y)) : {u : Strip P x y // u.Nonstationary} :=
    ⟨aS (family s),hmove s⟩
  have hrep : Continuous rep :=
    Continuous.subtype_mk ((Φ).symm.continuous.comp hfamily) _
  let f := fun s ↦ NativeInterface.V2.stripPoint P x y (rep s)
  have hf : Continuous f :=
    (NativeInterface.V2.isQuotientMap_stripPoint P x y).continuous.comp hrep
  have hs := inactive_stationary_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq hw
  have hends : cr w x = cr w y := (stationaryStrip_endpoints (A w) (bS w u.val) hs).symm
  have he : f ⁻¹' {NativeInterface.V2.stripPoint P x y u} = {bS w u.val} := by
    ext s
    change f s = NativeInterface.V2.stripPoint P x y u ↔ s = bS w u.val
    constructor
    · intro heq
      obtain ⟨a,ha⟩ := Quotient.exact heq
      have hcomponent (r : ℝ) (t : ChordInterval) :
          s.map (stripParameter r,t) = (bS w u.val).map (stripParameter (r+a),t) := by
        have h := ha r t
        change (aS (family s)).map _ = u.val.map _ at h
        rw [← assembleStrip_blockStrip ι A P hH hJ hL₀ hL₁ u.val] at h
        have h' := (assembleStrip_map_eq_iff ι A P hH hJ hL₀ hL₁ _ _ _ _).1 h w
        simpa only [family,update_self] using h'
      have hstat : StationaryStrip (A w) s := by
        apply (stationaryStrip_iff_not_nonstationary (A w) s).2
        rintro ⟨r,r',t,hne⟩
        apply hne
        exact (hcomponent r t).trans ((hs (stripParameter (r+a),t)).trans
          ((hs (stripParameter (r'+a),t)).symm.trans (hcomponent r' t).symm))
      exact (eq_stationaryStripOfEq hends s hstat).trans
        (eq_stationaryStripOfEq hends (bS w u.val) hs).symm
    · rintro rfl
      have hfamily0 : family (bS w u.val) = fun z ↦ bS z u.val := by
        exact update_eq_self w _
      apply congrArg (NativeInterface.V2.stripPoint P x y)
      apply Subtype.ext
      change aS (family (bS w u.val)) = u.val
      rw [hfamily0,assembleStrip_blockStrip]
  rw [← he]
  exact hq.preimage hf

variable (v : V) (h : ∀ w, w ≠ v →
    chordRestrict ι A P hH hL₀ hL₁ w x = chordRestrict ι A P hH hL₀ hL₁ w y)

/-- A condition only on the fixed inactive endpoint factors. -/
def inactiveOpen : Prop :=
  ∀ (w : V) (hw : w ≠ v),
    IsOpen ({stationaryStripOfEq (h w hw)} : Set (Strip (A w) (cr w x) (cr w y)))

/-- Openness of insertion requires isolation only in its inactive factors. -/
theorem isOpenMap_insertFamily_of_inactive (ho : inactiveOpen ι A P hH hL₀ hL₁ v h) :
    IsOpenMap (insertFamily ι A P hH hL₀ hL₁ v h) := by
  intro U hU
  let t₀ : ∀ w, Set (Strip (A w) (cr w x) (cr w y)) :=
    fun w ↦ if hw : w = v then univ else {stationaryStripOfEq (h w hw)}
  have himage : insertFamily ι A P hH hL₀ hL₁ v h '' U = Set.pi univ (update t₀ v U) := by
    ext b
    constructor
    · rintro ⟨s,hs,rfl⟩ w _
      by_cases hw : w = v
      · subst w
        rw [update_self,insertFamily_self]
        exact hs
      · rw [update_of_ne hw,insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw]
        simp only [t₀,hw,↓reduceDIte,mem_singleton_iff]
    · intro hb
      refine ⟨b v,?_,?_⟩
      · have hv := hb v (mem_univ v)
        rwa [update_self] at hv
      · funext w
        by_cases hw : w = v
        · subst w
          rw [insertFamily_self]
        · have hh := hb w (mem_univ w)
          rw [update_of_ne hw] at hh
          simp only [t₀,hw,↓reduceDIte,mem_singleton_iff] at hh
          rw [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw,hh]
  rw [himage]
  refine isOpen_set_pi finite_univ fun w _ ↦ ?_
  by_cases hw : w = v
  · subst w
    rw [update_self]
    exact hU
  · rw [update_of_ne hw]
    simp only [t₀,hw,↓reduceDIte]
    exact ho w hw

/-- Inactive isolation makes insertion an open map on actual translation orbits. -/
theorem isOpenMap_insertModuli_of_inactive (ho : inactiveOpen ι A P hH hL₀ hL₁ v h) :
    IsOpenMap (insertModuli ι A P hH hJ hL₀ hL₁ v h) := by
  have hi : IsOpenMap fun s : Strip (A v) (cr v x) (cr v y) ↦
      aS (insertFamily ι A P hH hL₀ hL₁ v h s) :=
    (Φ).symm.isOpenMap.comp (isOpenMap_insertFamily_of_inactive ι A P hH hL₀ hL₁ v h ho)
  have hrep : IsOpenMap (insertRep ι A P hH hJ hL₀ hL₁ v h) :=
    hi.subtype_map (t := {u | u.Nonstationary}) (isOpen_nonstationary _ _)
      (fun u hu ↦ (insertRep ι A P hH hJ hL₀ hL₁ v h ⟨u,hu⟩).property)
  apply IsOpenMap.of_comp
    (NativeInterface.V2.isQuotientMap_stripPoint (A v) (cr v x) (cr v y)).continuous
    (NativeInterface.V2.isQuotientMap_stripPoint (A v) (cr v x) (cr v y)).surjective
  exact (NativeInterface.V2.isOpenMap_stripPoint P x y).comp hrep

/-- An inserted orbit is isolated exactly when its active orbit and its fixed
inactive stationary factors are isolated. -/
theorem isOpen_singleton_insertModuli_iff_inactive (q : StripModuli (cr v x) (cr v y)) :
    IsOpen ({insertModuli ι A P hH hJ hL₀ hL₁ v h q} : Set (StripModuli x y)) ↔
      IsOpen ({q} : Set (StripModuli (cr v x) (cr v y))) ∧
        inactiveOpen ι A P hH hL₀ hL₁ v h := by
  constructor
  · intro hq
    constructor
    · have he : insertModuli ι A P hH hJ hL₀ hL₁ v h ⁻¹'
          {insertModuli ι A P hH hJ hL₀ hL₁ v h q} = {q} := by
        ext q'
        exact (insertModuli_injective ι A P hH hJ hL₀ hL₁ v h).eq_iff
      rw [← he]
      exact hq.preimage (continuous_insertModuli ι A P hH hJ hL₀ hL₁ v h)
    · induction q using Quotient.inductionOn with
      | h s =>
        have hv : (bS v (insertRep ι A P hH hJ hL₀ hL₁ v h s).val).Nonstationary := by
          change (bS v (aS (insertFamily ι A P hH hL₀ hL₁ v h s.val))).Nonstationary
          rw [blockStrip_assembleStrip,insertFamily_self]
          exact s.property
        intro w hw
        have ho := inactive_isOpen_singleton_of_isolated ι A P hH hJ hL₀ hL₁
          (insertRep ι A P hH hJ hL₀ hL₁ v h s) v hv hq hw
        change IsOpen ({bS w (aS (insertFamily ι A P hH hL₀ hL₁ v h s.val))} : Set _) at ho
        rwa [blockStrip_assembleStrip,insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw] at ho
  · rintro ⟨hq,ho⟩
    simpa only [image_singleton] using
      isOpenMap_insertModuli_of_inactive ι A P hH hJ hL₀ hL₁ v h ho {q} hq

end JainFirst.Unconditional.PSS
