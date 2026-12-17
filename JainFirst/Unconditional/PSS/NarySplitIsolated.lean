module

public import JainFirst.Unconditional.PSS.NarySplitStrips
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Floer.SplitProductStripsCore
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.Strip
import all JainFirst.Floer.HamiltonianStationaryStrip
import all JainFirst.Floer.StripTopologyCore

/-!
# Isolated strips of block-split data: exactly one active block

For literal block-split strip data `P` on `Δ → UnitSphere` (package G6-T(a)):

* `not_isolated_of_two_active`: if two different blocks of an actual strip move, shifting one
  block alone gives a continuous injective real family in the native translation quotient, so
  the orbit is not isolated;
* `insertModuli`: inserting a moving factor strip into block `v`, with the actual stationary
  chords in all other blocks, is a continuous injective open map of native quotients (open
  because every stationary strip is an open point of its full strip space, `hstat`), so it
  preserves and reflects isolation;
* `narySplitRigidEquiv`: the isolated orbits of `P` from `x` to `y` are exactly the pairs of a
  block `v` with `x` and `y` agreeing away from `v` and an isolated factor orbit in block `v`.

The only geometric input beyond the split form of the data is `hstat` (isolation of the
stationary strip of every factor chord in its full strip space), which
`V4.isOpen_singleton_chordStationaryStrip` supplies from factor nondegeneracy.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! The two elementary topology facts below are restated locally to avoid importing
binary product regularity merely to use openness and stationarity of native maps. -/

section NativeTopology

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {a a' : HamiltonianChord A L₀ L₁}

private theorem stationaryStrip_iff_not_nonstationary (u : Strip A a a') :
    StationaryStrip A u ↔ ¬ u.Nonstationary := by
  constructor
  · intro hu
    rintro ⟨s, s', t, h⟩
    exact h ((hu (stripParameter s, t)).trans (hu (stripParameter s', t)).symm)
  · intro hu
    have he : u.map = chordStationaryMap A a := by
      apply compactStripMap_ext
      intro s t
      have hconst : (fun r : ℝ ↦ u.map (stripParameter r, t)) =
          fun _ ↦ u.map (stripParameter s, t) := by
        funext r
        exact not_ne_iff.mp (fun h ↦ hu ⟨r, s, t, h⟩)
      have hlim := (u.map.continuous.tendsto (chordFinish, t)).comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
      change Filter.Tendsto (fun r : ℝ ↦ u.map (stripParameter r, t))
        Filter.atTop (𝓝 (u.map (chordFinish, t))) at hlim
      rw [hconst, u.atInput] at hlim
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    intro z
    rw [he]
    rfl

omit A in
private theorem isOpen_nonstationary {B : StripData form}
    (a a' : HamiltonianChord B L₀ L₁) :
    IsOpen {u : Strip B a a' | u.Nonstationary} := by
  have he : {u : Strip B a a' | u.Nonstationary} =
      ⋃ s : ℝ, ⋃ s' : ℝ, ⋃ t : ChordInterval,
        {u | u.map (stripParameter s, t) ≠ u.map (stripParameter s', t)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Strip.Nonstationary]
  rw [he]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro s'
  apply isOpen_iUnion
  intro t
  exact isOpen_ne_fun
    (continuous_eval.comp (continuous_induced_dom.prodMk continuous_const))
    (continuous_eval.comp (continuous_induced_dom.prodMk continuous_const))

end NativeTopology

/-! ### The one-active-block rigid type (pure combinatorics) -/

/-- Rigid one-active-block configurations between two families of factor generators: an active
block `v`, agreement of the two families away from `v`, and an element of the factor fibre. -/
@[expose] def NaryRigid {V : Type} {X : V → Type} (S : ∀ v, X v → X v → Type) (a b : ∀ v, X v) :=
  Σ v : V, PLift (∀ w, w ≠ v → a w = b w) × S v (a v) (b v)

/-! ### Stationary strips between equal chords -/

section Stationary

variable {κ' : Type} [Fintype κ'] {B : StripData (sphereProductForm κ')}
  {K₀ K₁ : Set (κ' → UnitSphere)} {a b : HamiltonianChord B K₀ K₁}

/-- The actual stationary strip, between two equal chords. -/
def stationaryStripOfEq (h : a = b) : Strip B a b where
  map := chordStationaryMap B a
  atOutput t := congrArg (fun c : HamiltonianChord B K₀ K₁ ↦ c.val t) h
  atInput _ := rfl
  atLower _ := a.property.1
  atUpper _ := a.property.2.1
  smooth := (chordStationaryStrip B a).smooth
  equation := (chordStationaryStrip B a).equation
  finiteEnergy := (chordStationaryStrip B a).finiteEnergy

theorem stationaryStripOfEq_map (h : a = b) :
    (stationaryStripOfEq h).map = chordStationaryMap B a := by
  unfold stationaryStripOfEq
  rfl

theorem isOpen_singleton_stationaryStripOfEq
    (hs : IsOpen ({chordStationaryStrip B a} : Set (Strip B a a))) (h : a = b) :
    IsOpen ({stationaryStripOfEq h} : Set (Strip B a b)) := by
  subst h
  have he : stationaryStripOfEq (rfl : a = a) = chordStationaryStrip B a :=
    strip_ext_map rfl
  rw [he]
  exact hs

theorem eq_stationaryStripOfEq (h : a = b) (u : Strip B a b) (hu : StationaryStrip B u) :
    u = stationaryStripOfEq h :=
  strip_ext_map (ContinuousMap.ext fun z ↦ hu z)

end Stationary

variable {V : Type} [Fintype V] [DecidableEq V] {κ : V → Type} [∀ v, Fintype (κ v)]
  {Δ : Type} [Fintype Δ] (ι : (Σ v, κ v) ≃ Δ)
  (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x) (v : V)
    (i : κ v), P.complexStructure.tangentEndomorphism (t, x) w (ι ⟨v, i⟩) =
      (A v).complexStructure.tangentEndomorphism (t, blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v, j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁
local notation "bS" => blockStrip ι A P hH hJ hL₀ hL₁
local notation "aS" => assembleStrip ι A P hH hJ hL₀ hL₁
local notation "Φ" => blockStripHomeomorph ι A P hH hJ hL₀ hL₁

theorem blockStrip_assembleStrip (b : ∀ v, Strip (A v) (cr v x) (cr v y)) (v : V) :
    bS v (aS b) = b v :=
  congrFun ((blockStripEquiv ι A P hH hJ hL₀ hL₁).right_inv b) v

theorem assembleStrip_blockStrip (u : Strip P x y) : aS (fun v ↦ bS v u) = u :=
  (blockStripEquiv ι A P hH hJ hL₀ hL₁).left_inv u

theorem assembleStrip_map_eq_iff (b b' : ∀ v, Strip (A v) (cr v x) (cr v y))
    (q q' : ChordInterval × ChordInterval) :
    (aS b).map q = (aS b').map q' ↔ ∀ v, (b v).map q = (b' v).map q' := by
  constructor
  · intro h v
    have := congrArg (blockRestrict ι v) h
    change blockRestrict ι v (blockAssemble ι fun v ↦ (b v).map q) =
      blockRestrict ι v (blockAssemble ι fun v ↦ (b' v).map q') at this
    rwa [blockRestrict_assemble, blockRestrict_assemble] at this
  · intro h
    change blockAssemble ι (fun v ↦ (b v).map q) = blockAssemble ι (fun v ↦ (b' v).map q')
    exact congrArg (blockAssemble ι) (funext h)

/-! ### Two moving blocks are never isolated -/

section RelativeShift

variable (u : Strip P x y) (v : V)

/-- Shift block `v` of `u` alone. -/
def shiftedFamily (r : ℝ) : ∀ w, Strip (A w) (cr w x) (cr w y) :=
  update (fun w ↦ bS w u) v ((bS v u).longitudinalShift r)

theorem continuous_shiftedFamily : Continuous (shiftedFamily ι A P hH hJ hL₀ hL₁ u v) := by
  refine continuous_const.update v ?_
  apply continuous_induced_rng.2
  change Continuous fun r : ℝ ↦ ((bS v u).longitudinalShift r).map
  simp only [Strip.longitudinalShift_map]
  exact continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)

/-- The relative block shift stays in the moving-solution carrier. -/
def relativeBlockShift {v' : V} (hv' : v' ≠ v) (hns : (bS v' u).Nonstationary) (r : ℝ) :
    {w : Strip P x y // w.Nonstationary} :=
  ⟨aS (shiftedFamily ι A P hH hJ hL₀ hL₁ u v r),
    (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ _).2 ⟨v', by
      rw [blockStrip_assembleStrip, shiftedFamily, update_of_ne hv']
      exact hns⟩⟩

theorem continuous_relativeBlockShiftPoint {v' : V} (hv' : v' ≠ v)
    (hns : (bS v' u).Nonstationary) :
    Continuous fun r ↦ NativeInterface.V2.stripPoint P x y
      (relativeBlockShift ι A P hH hJ hL₀ hL₁ u v hv' hns r) := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact (Φ).symm.continuous.comp (continuous_shiftedFamily ι A P hH hJ hL₀ hL₁ u v)

theorem relativeBlockShiftPoint_injective {v' : V} (hv' : v' ≠ v)
    (hns : (bS v' u).Nonstationary) (hv : (bS v u).Nonstationary) :
    Injective fun r ↦ NativeInterface.V2.stripPoint P x y
      (relativeBlockShift ι A P hH hJ hL₀ hL₁ u v hv' hns r) := by
  intro a b hab
  obtain ⟨r, hr⟩ := Quotient.exact hab
  have hblock := fun s t ↦ (assembleStrip_map_eq_iff ι A P hH hJ hL₀ hL₁ _ _ _ _).1 (hr s t)
  have hsecond : compactStripShift r (bS v' u).map = (bS v' u).map := by
    apply compactStripMap_ext
    intro s t
    have h := hblock s t v'
    simp only [shiftedFamily, update_of_ne hv'] at h
    rw [compactStripShift_finite]
    exact h.symm
  have hr0 := ((bS v' u).compactStripShift_eq_self_iff hns r).1 hsecond
  subst r
  have hfirst : compactStripShift a (bS v u).map = compactStripShift b (bS v u).map := by
    apply compactStripMap_ext
    intro s t
    have h := hblock s t v
    simp only [shiftedFamily, update_self, Strip.longitudinalShift_map, add_zero] at h
    exact h
  have hperiod : compactStripShift (b - a) (bS v u).map = (bS v u).map := by
    rw [sub_eq_add_neg, add_comm b (-a), compactStripShift_add, ← hfirst,
      ← compactStripShift_add, neg_add_cancel, compactStripShift_zero]
  exact (sub_eq_zero.mp (((bS v u).compactStripShift_eq_self_iff hv (b - a)).1 hperiod)).symm

theorem shiftedFamily_zero : shiftedFamily ι A P hH hJ hL₀ hL₁ u v 0 = fun w ↦ bS w u := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [shiftedFamily, update_self]
    exact strip_ext_map (by rw [Strip.longitudinalShift_map, compactStripShift_zero])
  · rw [shiftedFamily, update_of_ne hw]

/-- **A product strip with two moving blocks is not isolated** in the native quotient. -/
theorem not_isolated_of_two_active {v' : V} (hv' : v' ≠ v) (hns : (bS v' u).Nonstationary)
    (hu : u.Nonstationary) (hv : (bS v u).Nonstationary) :
    ¬ IsOpen ({NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} : Set (StripModuli x y)) := by
  intro hopen
  let f := fun r ↦ NativeInterface.V2.stripPoint P x y
    (relativeBlockShift ι A P hH hJ hL₀ hL₁ u v hv' hns r)
  have hf : Continuous f := continuous_relativeBlockShiftPoint ι A P hH hJ hL₀ hL₁ u v hv' hns
  have hinj : Injective f := relativeBlockShiftPoint_injective ι A P hH hJ hL₀ hL₁ u v hv' hns hv
  have h0 : f 0 = NativeInterface.V2.stripPoint P x y ⟨u, hu⟩ := by
    change NativeInterface.V2.stripPoint P x y _ = _
    congr 1
    apply Subtype.ext
    change aS (shiftedFamily ι A P hH hJ hL₀ hL₁ u v 0) = u
    rw [shiftedFamily_zero]
    exact assembleStrip_blockStrip ι A P hH hJ hL₀ hL₁ u
  have hpre : f ⁻¹' {NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} = ({0} : Set ℝ) := by
    ext a
    change f a = NativeInterface.V2.stripPoint P x y ⟨u, hu⟩ ↔ a = 0
    rw [← h0]
    exact hinj.eq_iff
  have hopen0 : IsOpen ({0} : Set ℝ) := by
    rw [← hpre]
    exact hopen.preimage hf
  exact (Filter.NeBot.ne (inferInstance : Filter.NeBot (𝓝[≠] (0 : ℝ))))
    ((isOpen_singleton_iff_punctured_nhds (0 : ℝ)).mp hopen0)

end RelativeShift

/-! ### Stationary insertion into one block -/

section Insertion

variable (v : V)
  (h : ∀ w, w ≠ v → chordRestrict ι A P hH hL₀ hL₁ w x = chordRestrict ι A P hH hL₀ hL₁ w y)

/-- The family with the given strip in block `v` and the actual stationary chords elsewhere. -/
def insertFamily (s : Strip (A v) (cr v x) (cr v y)) : ∀ w, Strip (A w) (cr w x) (cr w y) :=
  fun w ↦ if hw : w = v then hw ▸ s else stationaryStripOfEq (h w hw)

theorem insertFamily_self (s : Strip (A v) (cr v x) (cr v y)) :
    insertFamily ι A P hH hL₀ hL₁ v h s v = s := by
  unfold insertFamily
  split_ifs with hw
  · rfl
  · exact absurd rfl hw

theorem insertFamily_ne (s : Strip (A v) (cr v x) (cr v y)) {w : V} (hw : w ≠ v) :
    insertFamily ι A P hH hL₀ hL₁ v h s w = stationaryStripOfEq (h w hw) := by
  unfold insertFamily
  split_ifs with hw'
  · exact absurd hw' hw
  · rfl

theorem continuous_insertFamily :
    Continuous (insertFamily ι A P hH hL₀ hL₁ v h) := by
  refine continuous_pi fun w ↦ ?_
  by_cases hw : w = v
  · subst hw
    simp only [insertFamily_self]
    exact continuous_id
  · simp only [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw]
    exact continuous_const

/-- Stationary insertion preserves the moving-solution carrier. -/
def insertRep (s : {s : Strip (A v) (cr v x) (cr v y) // s.Nonstationary}) :
    {u : Strip P x y // u.Nonstationary} :=
  ⟨aS (insertFamily ι A P hH hL₀ hL₁ v h s.val),
    (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ _).2 ⟨v, by
      rw [blockStrip_assembleStrip, insertFamily_self]
      exact s.property⟩⟩

theorem insertFamily_map_eq_iff (s s' : Strip (A v) (cr v x) (cr v y))
    (q q' : ChordInterval × ChordInterval) (hq : q.2 = q'.2) :
    (aS (insertFamily ι A P hH hL₀ hL₁ v h s)).map q =
      (aS (insertFamily ι A P hH hL₀ hL₁ v h s')).map q' ↔ s.map q = s'.map q' := by
  rw [assembleStrip_map_eq_iff]
  constructor
  · intro hall
    have := hall v
    rwa [insertFamily_self, insertFamily_self] at this
  · intro hs w
    by_cases hw : w = v
    · subst hw
      rw [insertFamily_self, insertFamily_self]
      exact hs
    · rw [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw, insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw,
        stationaryStripOfEq_map]
      change (cr w x).val q.2 = (cr w x).val q'.2
      rw [hq]

theorem insertRep_relation (s s' : {s : Strip (A v) (cr v x) (cr v y) // s.Nonstationary})
    (hs : (stripTranslation (cr v x) (cr v y)).r s s') :
    (stripTranslation x y).r (insertRep ι A P hH hJ hL₀ hL₁ v h s)
      (insertRep ι A P hH hJ hL₀ hL₁ v h s') := by
  obtain ⟨r, hr⟩ := hs
  exact ⟨r, fun a t ↦ (insertFamily_map_eq_iff ι A P hH hJ hL₀ hL₁ v h s.val s'.val
    (stripParameter a, t) (stripParameter (a + r), t) rfl).2 (hr a t)⟩

/-- The actual stationary insertion on native strip orbits. -/
def insertModuli : StripModuli (cr v x) (cr v y) → StripModuli x y :=
  Quotient.map (insertRep ι A P hH hJ hL₀ hL₁ v h) (insertRep_relation ι A P hH hJ hL₀ hL₁ v h)

theorem continuous_insertModuli : Continuous (insertModuli ι A P hH hJ hL₀ hL₁ v h) := by
  refine continuous_quot_map (insertRep_relation ι A P hH hJ hL₀ hL₁ v h) ?_
  refine Continuous.subtype_mk ?_ _
  exact (Φ).symm.continuous.comp
    ((continuous_insertFamily ι A P hH hL₀ hL₁ v h).comp continuous_subtype_val)

theorem insertModuli_injective : Injective (insertModuli ι A P hH hJ hL₀ hL₁ v h) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h s =>
    induction q' using Quotient.inductionOn with
    | h s' =>
      intro hq
      obtain ⟨r, hr⟩ := Quotient.exact hq
      apply Quotient.sound
      exact ⟨r, fun a t ↦ (insertFamily_map_eq_iff ι A P hH hJ hL₀ hL₁ v h s.val s'.val
        (stripParameter a, t) (stripParameter (a + r), t) rfl).1 (hr a t)⟩

variable (hstat : ∀ w (c : HamiltonianChord (A w) (T₀ w) (T₁ w)),
  IsOpen ({chordStationaryStrip (A w) c} : Set (Strip (A w) c c)))

include hstat in
theorem isOpenMap_insertFamily : IsOpenMap (insertFamily ι A P hH hL₀ hL₁ v h) := by
  intro U hU
  let t₀ : ∀ w, Set (Strip (A w) (cr w x) (cr w y)) :=
    fun w ↦ if hw : w = v then univ else {stationaryStripOfEq (h w hw)}
  have himage : insertFamily ι A P hH hL₀ hL₁ v h '' U = Set.pi univ (update t₀ v U) := by
    ext b
    constructor
    · rintro ⟨s, hs, rfl⟩ w _
      by_cases hw : w = v
      · subst hw
        rw [update_self, insertFamily_self]
        exact hs
      · rw [update_of_ne hw, insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw]
        simp only [t₀, hw, ↓reduceDIte, mem_singleton_iff]
    · intro hb
      refine ⟨b v, ?_, ?_⟩
      · have := hb v (mem_univ v)
        rwa [update_self] at this
      · funext w
        by_cases hw : w = v
        · subst hw
          rw [insertFamily_self]
        · have := hb w (mem_univ w)
          rw [update_of_ne hw] at this
          simp only [t₀, hw, ↓reduceDIte, mem_singleton_iff] at this
          rw [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw, this]
  rw [himage]
  refine isOpen_set_pi finite_univ fun w _ ↦ ?_
  by_cases hw : w = v
  · subst hw
    rw [update_self]
    exact hU
  · rw [update_of_ne hw]
    simp only [t₀, hw, ↓reduceDIte]
    exact isOpen_singleton_stationaryStripOfEq (hstat w (cr w x)) (h w hw)

include hstat in
/-- Insertion is open on native orbits, from isolation of every stationary strip. -/
theorem isOpenMap_insertModuli : IsOpenMap (insertModuli ι A P hH hJ hL₀ hL₁ v h) := by
  have hi : IsOpenMap fun s : Strip (A v) (cr v x) (cr v y) ↦
      aS (insertFamily ι A P hH hL₀ hL₁ v h s) :=
    (Φ).symm.isOpenMap.comp (isOpenMap_insertFamily ι A P hH hL₀ hL₁ v h hstat)
  have hrep : IsOpenMap (insertRep ι A P hH hJ hL₀ hL₁ v h) :=
    hi.subtype_map (t := {u | u.Nonstationary}) (isOpen_nonstationary _ _) (fun u hu ↦
      (insertRep ι A P hH hJ hL₀ hL₁ v h ⟨u, hu⟩).property)
  apply IsOpenMap.of_comp
    (NativeInterface.V2.isQuotientMap_stripPoint (A v) (cr v x) (cr v y)).continuous
    (NativeInterface.V2.isQuotientMap_stripPoint (A v) (cr v x) (cr v y)).surjective
  exact (NativeInterface.V2.isOpenMap_stripPoint P x y).comp hrep

include hstat in
/-- An inserted orbit is isolated exactly when the factor orbit is. -/
theorem isOpen_singleton_insertModuli_iff (q : StripModuli (cr v x) (cr v y)) :
    IsOpen ({insertModuli ι A P hH hJ hL₀ hL₁ v h q} : Set (StripModuli x y)) ↔
      IsOpen ({q} : Set (StripModuli (cr v x) (cr v y))) := by
  constructor
  · intro ho
    have he : insertModuli ι A P hH hJ hL₀ hL₁ v h ⁻¹' {insertModuli ι A P hH hJ hL₀ hL₁ v h q} =
        {q} := by
      ext q'
      exact (insertModuli_injective ι A P hH hJ hL₀ hL₁ v h).eq_iff
    rw [← he]
    exact ho.preimage (continuous_insertModuli ι A P hH hJ hL₀ hL₁ v h)
  · intro ho
    simpa only [image_singleton] using
      isOpenMap_insertModuli ι A P hH hJ hL₀ hL₁ v h hstat {q} ho

end Insertion

/-! ### The rigid equivalence -/

section Rigid

variable (hstat : ∀ w (c : HamiltonianChord (A w) (T₀ w) (T₁ w)),
  IsOpen ({chordStationaryStrip (A w) c} : Set (Strip (A w) c c)))

include hstat in
/-- Insert an isolated factor orbit with agreeing inactive chords. -/
def rigidToIsolated :
    NaryRigid (fun w (a b : HamiltonianChord (A w) (T₀ w) (T₁ w)) ↦ IsolatedStrip a b)
      (fun w ↦ cr w x) (fun w ↦ cr w y) → IsolatedStrip x y :=
  fun ⟨v, ⟨h⟩, q⟩ ↦ ⟨insertModuli ι A P hH hJ hL₀ hL₁ v h q.val,
    (isOpen_singleton_insertModuli_iff ι A P hH hJ hL₀ hL₁ v h hstat q.val).2 q.property⟩

theorem rigidToIsolated_injective :
    Injective (rigidToIsolated ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)) := by
  rintro ⟨v, ⟨h⟩, ⟨q, hq⟩⟩ ⟨v', ⟨h'⟩, ⟨q', hq'⟩⟩ he
  have he' : insertModuli ι A P hH hJ hL₀ hL₁ v h q = insertModuli ι A P hH hJ hL₀ hL₁ v' h' q' :=
    congrArg Subtype.val he
  by_cases hvv : v = v'
  · subst hvv
    have hqq : q = q' := insertModuli_injective ι A P hH hJ hL₀ hL₁ v h he'
    subst hqq
    rfl
  · exfalso
    induction q using Quotient.inductionOn with
    | h s =>
      induction q' using Quotient.inductionOn with
      | h s' =>
        obtain ⟨r, hr⟩ := Quotient.exact he'
        obtain ⟨a, a', t, hne⟩ := s.property
        apply hne
        have hv := fun a ↦ (assembleStrip_map_eq_iff ι A P hH hJ hL₀ hL₁ _ _ _ _).1 (hr a t) v
        have h1 := hv a
        have h2 := hv a'
        change (insertFamily ι A P hH hL₀ hL₁ v h s.val v).map _ =
          (insertFamily ι A P hH hL₀ hL₁ v' h' s'.val v).map _ at h1 h2
        rw [insertFamily_self, insertFamily_ne ι A P hH hL₀ hL₁ v' h' _ hvv,
          stationaryStripOfEq_map] at h1 h2
        exact h1.trans h2.symm

include hstat in
theorem rigidToIsolated_surjective :
    Surjective (rigidToIsolated ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)) := by
  classical
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h u =>
    obtain ⟨v, hv⟩ := (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ u.val).1 u.property
    have hstatw : ∀ w, w ≠ v → StationaryStrip (A w) (bS w u.val) := by
      intro w hw
      refine (stationaryStrip_iff_not_nonstationary (A w) _).2 fun hns ↦ ?_
      exact not_isolated_of_two_active ι A P hH hJ hL₀ hL₁ u.val v hw hns u.property hv hq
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
    have hiso : IsOpen ({NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y) ⟨bS v u.val, hv⟩} :
        Set (StripModuli (cr v x) (cr v y))) := by
      rw [← isOpen_singleton_insertModuli_iff ι A P hH hJ hL₀ hL₁ v h hstat, himg]
      exact hq
    exact ⟨⟨v, ⟨h⟩, ⟨_, hiso⟩⟩, Subtype.ext himg⟩

/-- **G6-T(a). Isolated orbits of block-split data have exactly one active block.** The actual
isolated product strip orbits from `x` to `y` are the one-active-block rigid configurations:
an active block `v`, equality of the factor chords of `x` and `y` away from `v`, and an actual
isolated factor orbit in block `v`. -/
def narySplitRigidEquiv : IsolatedStrip x y ≃
    NaryRigid (fun w (a b : HamiltonianChord (A w) (T₀ w) (T₁ w)) ↦ IsolatedStrip a b)
      (fun w ↦ cr w x) (fun w ↦ cr w y) :=
  (Equiv.ofBijective (rigidToIsolated ι A P hH hJ hL₀ hL₁ hstat)
    ⟨rigidToIsolated_injective ι A P hH hJ hL₀ hL₁ hstat,
      rigidToIsolated_surjective ι A P hH hJ hL₀ hL₁ hstat⟩).symm

theorem narySplitRigidEquiv_symm_apply (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y)
    (q : IsolatedStrip (cr v x) (cr v y)) :
    (narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)).symm
        (⟨v, ⟨h⟩, q⟩ : NaryRigid
          (fun w (a b : HamiltonianChord (A w) (T₀ w) (T₁ w)) ↦ IsolatedStrip a b)
          (fun w ↦ cr w x) (fun w ↦ cr w y)) =
      ⟨insertModuli ι A P hH hJ hL₀ hL₁ v h q.val,
        (isOpen_singleton_insertModuli_iff ι A P hH hJ hL₀ hL₁ v h hstat q.val).2 q.property⟩ := by
  unfold narySplitRigidEquiv
  rw [Equiv.symm_symm]
  rfl

end Rigid

end JainFirst.Unconditional.PSS
