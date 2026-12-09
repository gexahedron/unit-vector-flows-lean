module

public import JainFirst.Floer.SplitProductTopology
public import JainFirst.Floer.SplitProductIsolatedFactors
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.Floer.SplitProductTopology
import all JainFirst.Floer.HamiltonianStationaryStrip
import all JainFirst.NativeInterface.V2.Strips

/-! Inserting the actual stationary chord gives continuous injective maps
between the native translation quotients. If the stationary solution is
isolated in the full parametrized strip space, these maps are open, and
isolation is equivalent to isolation of the moving factor. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Nonstationary

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  (a a' : HamiltonianChord A L₀ L₁)

/-- Moving solutions form an open subset of the actual compact-open strip space. -/
theorem isOpen_nonstationary : IsOpen {u : Strip A a a' | u.Nonstationary} := by
  have he : {u : Strip A a a' | u.Nonstationary} =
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

end Nonstationary

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}

section Right

variable (a a' : HamiltonianChord A L₀ L₁) (b : HamiltonianChord B K₀ K₁)

/-- Pair a genuine strip with the actual stationary Hamiltonian chord. -/
def stationaryRightStrip (u : Strip A a a') :
    Strip P (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b) :=
  stripPair A B P hAform hBform hH hJ u (chordStationaryStrip B b)

/-- Stationary insertion preserves the moving-solution carrier. -/
def stationaryRightRepresentative (u : {u : Strip A a a' // u.Nonstationary}) :
    {v : Strip P (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b) // v.Nonstationary} := by
  refine ⟨stationaryRightStrip A B P hAform hBform hH hJ a a' b u.val, ?_⟩
  obtain ⟨s, s', t, ht⟩ := u.property
  refine ⟨s, s', t, fun he ↦ ht ?_⟩
  simpa only [stationaryRightStrip, stripPair, ContinuousMap.prod_eval] using congrArg Prod.fst he

private theorem stationaryRightRepresentative_relation
    (u v : {u : Strip A a a' // u.Nonstationary})
    (h : (stripTranslation a a').r u v) :
    (stripTranslation (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b)).r
        (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b u)
        (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b v) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun s t ↦ ?_⟩
  exact Prod.ext (hr s t) rfl

/-- The actual stationary insertion descends to native strip orbits. -/
def stationaryRightModuliMap : StripModuli a a' →
    StripModuli (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b) :=
  Quotient.map (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b)
    (stationaryRightRepresentative_relation A B P hAform hBform hH hJ a a' b)

private theorem continuous_stationaryRightRepresentative :
    Continuous (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.2
  have hm : Continuous (fun u : {u : Strip A a a' // u.Nonstationary} ↦ u.val.map) :=
    continuous_induced_dom.comp continuous_subtype_val
  exact ContinuousMap.continuous_prodMk.comp
    (hm.prodMk continuous_const)

/-- Continuity uses the native compact-open and quotient topologies. -/
theorem continuous_stationaryRightModuliMap :
    Continuous (stationaryRightModuliMap A B P hAform hBform hH hJ a a' b) :=
  continuous_quot_map (stationaryRightRepresentative_relation A B P hAform hBform hH hJ a a' b)
    (continuous_stationaryRightRepresentative A B P hAform hBform hH hJ a a' b)

/-- Equality of product orbits retains precisely equality of moving-factor orbits. -/
theorem stationaryRightModuliMap_injective :
    Injective (stationaryRightModuliMap A B P hAform hBform hH hJ a a' b) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h u =>
    induction q' using Quotient.inductionOn with
    | h v =>
      intro h
      obtain ⟨r, hr⟩ := Quotient.exact h
      apply Quotient.sound
      exact ⟨r, fun s t ↦ congrArg Prod.fst (hr s t)⟩

/-- Isolation of the actual stationary solution makes insertion an open
map. This premise concerns the full parametrized native strip space. -/
theorem isOpenMap_stationaryRightModuliMap
    (hstationary : IsOpen ({chordStationaryStrip B b} : Set (Strip B b b))) :
    IsOpenMap (stationaryRightModuliMap A B P hAform hBform hH hJ a a' b) := by
  have hp : IsOpenMap (fun u : Strip A a a' ↦ (u, chordStationaryStrip B b)) := by
    intro U hU
    have he : (fun u : Strip A a a' ↦ (u, chordStationaryStrip B b)) '' U =
        U ×ˢ {chordStationaryStrip B b} := by
      ext ⟨v, w⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨u, hu, rfl, rfl⟩
        exact ⟨hu, rfl⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨v, hv, rfl, rfl⟩
    rw [he]
    exact hU.prod hstationary
  have hi : IsOpenMap (stationaryRightStrip A B P hAform hBform hH hJ a a' b) :=
    (stripHomeomorph A B P hAform hBform hH hJ
      (x := chordPair A B P hAform hBform hH a b)
      (y := chordPair A B P hAform hBform hH a' b)).symm.isOpenMap.comp hp
  have hrep : IsOpenMap (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b) :=
    hi.subtype_map (t := {v | v.Nonstationary}) (isOpen_nonstationary a a') (fun u hu ↦
      (stationaryRightRepresentative A B P hAform hBform hH hJ a a' b ⟨u, hu⟩).property)
  apply IsOpenMap.of_comp
    (JainFirst.NativeInterface.V2.isQuotientMap_stripPoint A a a').continuous
    (JainFirst.NativeInterface.V2.isQuotientMap_stripPoint A a a').surjective
  exact (JainFirst.NativeInterface.V2.isOpenMap_stripPoint P
    (chordPair A B P hAform hBform hH a b)
    (chordPair A B P hAform hBform hH a' b)).comp hrep

/-- The true product orbit is isolated exactly when its moving factor is,
provided the inactive stationary solution is isolated in the full strip space. -/
theorem isOpen_singleton_stationaryRightModuliMap_iff
    (hstationary : IsOpen ({chordStationaryStrip B b} : Set (Strip B b b)))
    (q : StripModuli a a') :
    IsOpen ({stationaryRightModuliMap A B P hAform hBform hH hJ a a' b q} : Set _) ↔
      IsOpen ({q} : Set (StripModuli a a')) := by
  constructor
  · intro h
    have he : (stationaryRightModuliMap A B P hAform hBform hH hJ a a' b) ⁻¹'
        {stationaryRightModuliMap A B P hAform hBform hH hJ a a' b q} = {q} := by
      ext q'
      exact (stationaryRightModuliMap_injective A B P hAform hBform hH hJ a a' b).eq_iff
    rw [← he]
    exact h.preimage (continuous_stationaryRightModuliMap A B P hAform hBform hH hJ a a' b)
  · intro h
    simpa only [Set.image_singleton] using
      isOpenMap_stationaryRightModuliMap A B P hAform hBform hH hJ a a' b hstationary {q} h

end Right

section Left

variable (b b' : HamiltonianChord B K₀ K₁) (a : HamiltonianChord A L₀ L₁)

/-- Pair a genuine strip with the actual stationary Hamiltonian chord. -/
def stationaryLeftStrip (u : Strip B b b') :
    Strip P (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a b') :=
  stripPair A B P hAform hBform hH hJ (chordStationaryStrip A a) u

/-- Stationary insertion preserves the moving-solution carrier. -/
def stationaryLeftRepresentative (u : {u : Strip B b b' // u.Nonstationary}) :
    {v : Strip P (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a b') // v.Nonstationary} := by
  refine ⟨stationaryLeftStrip A B P hAform hBform hH hJ b b' a u.val, ?_⟩
  obtain ⟨s, s', t, ht⟩ := u.property
  refine ⟨s, s', t, fun he ↦ ht ?_⟩
  simpa only [stationaryLeftStrip, stripPair, ContinuousMap.prod_eval] using congrArg Prod.snd he

private theorem stationaryLeftRepresentative_relation
    (u v : {u : Strip B b b' // u.Nonstationary})
    (h : (stripTranslation b b').r u v) :
    (stripTranslation (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a b')).r
        (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a u)
        (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a v) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun s t ↦ ?_⟩
  exact Prod.ext rfl (hr s t)

/-- The actual stationary insertion descends to native strip orbits. -/
def stationaryLeftModuliMap : StripModuli b b' →
    StripModuli (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a b') :=
  Quotient.map (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a)
    (stationaryLeftRepresentative_relation A B P hAform hBform hH hJ b b' a)

private theorem continuous_stationaryLeftRepresentative :
    Continuous (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.2
  have hm : Continuous (fun u : {u : Strip B b b' // u.Nonstationary} ↦ u.val.map) :=
    continuous_induced_dom.comp continuous_subtype_val
  exact ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk hm)

/-- Continuity uses the native compact-open and quotient topologies. -/
theorem continuous_stationaryLeftModuliMap :
    Continuous (stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a) :=
  continuous_quot_map (stationaryLeftRepresentative_relation A B P hAform hBform hH hJ b b' a)
    (continuous_stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a)

/-- Equality of product orbits retains precisely equality of moving-factor orbits. -/
theorem stationaryLeftModuliMap_injective :
    Injective (stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h u =>
    induction q' using Quotient.inductionOn with
    | h v =>
      intro h
      obtain ⟨r, hr⟩ := Quotient.exact h
      apply Quotient.sound
      exact ⟨r, fun s t ↦ congrArg Prod.snd (hr s t)⟩

/-- Isolation of the actual stationary solution makes insertion an open
map. This premise concerns the full parametrized native strip space. -/
theorem isOpenMap_stationaryLeftModuliMap
    (hstationary : IsOpen ({chordStationaryStrip A a} : Set (Strip A a a))) :
    IsOpenMap (stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a) := by
  have hp : IsOpenMap (fun u : Strip B b b' ↦ (chordStationaryStrip A a, u)) := by
    intro U hU
    have he : (fun u : Strip B b b' ↦ (chordStationaryStrip A a, u)) '' U =
        {chordStationaryStrip A a} ×ˢ U := by
      ext ⟨v, w⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨u, hu, rfl, rfl⟩
        exact ⟨rfl, hu⟩
      · rintro ⟨rfl, hw⟩
        exact ⟨w, hw, rfl, rfl⟩
    rw [he]
    exact hstationary.prod hU
  have hi : IsOpenMap (stationaryLeftStrip A B P hAform hBform hH hJ b b' a) :=
    (stripHomeomorph A B P hAform hBform hH hJ
      (x := chordPair A B P hAform hBform hH a b)
      (y := chordPair A B P hAform hBform hH a b')).symm.isOpenMap.comp hp
  have hrep : IsOpenMap (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a) :=
    hi.subtype_map (t := {v | v.Nonstationary}) (isOpen_nonstationary b b') (fun u hu ↦
      (stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a ⟨u, hu⟩).property)
  apply IsOpenMap.of_comp
    (JainFirst.NativeInterface.V2.isQuotientMap_stripPoint B b b').continuous
    (JainFirst.NativeInterface.V2.isQuotientMap_stripPoint B b b').surjective
  exact (JainFirst.NativeInterface.V2.isOpenMap_stripPoint P
    (chordPair A B P hAform hBform hH a b)
    (chordPair A B P hAform hBform hH a b')).comp hrep

/-- The true product orbit is isolated exactly when its moving factor is,
provided the inactive stationary solution is isolated in the full strip space. -/
theorem isOpen_singleton_stationaryLeftModuliMap_iff
    (hstationary : IsOpen ({chordStationaryStrip A a} : Set (Strip A a a)))
    (q : StripModuli b b') :
    IsOpen ({stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a q} : Set _) ↔
      IsOpen ({q} : Set (StripModuli b b')) := by
  constructor
  · intro h
    have he : (stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a) ⁻¹'
        {stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a q} = {q} := by
      ext q'
      exact (stationaryLeftModuliMap_injective A B P hAform hBform hH hJ b b' a).eq_iff
    rw [← he]
    exact h.preimage (continuous_stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a)
  · intro h
    simpa only [Set.image_singleton] using
      isOpenMap_stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a hstationary {q} h

end Left

end JainFirst.Floer.SplitProduct
