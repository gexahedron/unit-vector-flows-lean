module

public import JainFirst.Floer.SplitProductStationaryInsertion
public import JainFirst.Floer.SplitProductCounts
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.Floer.SplitProductStationaryInsertion
import all JainFirst.Floer.HamiltonianStationaryStrip
import all JainFirst.NativeInterface.V2.Strips

/-! The actual isolated product strip orbits are the disjoint union of
isolated strips in one factor and equality of the other factor's chords.
The stationary-neighborhood premise is a property of the literal solution
space, supplied geometrically by `V4.isOpen_singleton_chordStationaryStrip`.
No rigid-space equivalence or count identity is assumed. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Isolated

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- Isolated points of the unchanged native nonstationary strip quotient. -/
abbrev IsolatedStrip (a a' : HamiltonianChord A L₀ L₁) :=
  {q : StripModuli a a' // IsOpen ({q} : Set (StripModuli a a'))}

end Isolated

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


/-- The two stationary insertions give disjoint sets of nonstationary orbits. -/
theorem stationary_insertions_disjoint (a : HamiltonianChord A L₀ L₁)
    (b : HamiltonianChord B K₀ K₁) (u : StripModuli a a) (v : StripModuli b b) :
    stationaryRightModuliMap A B P hAform hBform hH hJ a a b u ≠
      stationaryLeftModuliMap A B P hAform hBform hH hJ b b a v := by
  induction u using Quotient.inductionOn with
  | h u =>
    induction v using Quotient.inductionOn with
    | h v =>
      intro he
      obtain ⟨r, hr⟩ := Quotient.exact he
      obtain ⟨s, s', t, ht⟩ := u.property
      have hc (s : ℝ) : u.val.map (stripParameter s, t) = a.val t :=
        congrArg Prod.fst (hr s t)
      exact ht ((hc s).trans (hc s').symm)

variable
  (hsa : ∀ a : HamiltonianChord A L₀ L₁,
    IsOpen ({chordStationaryStrip A a} : Set (Strip A a a)))
  (hsb : ∀ b : HamiltonianChord B K₀ K₁,
    IsOpen ({chordStationaryStrip B b} : Set (Strip B b b)))
  (a a' : HamiltonianChord A L₀ L₁) (b b' : HamiltonianChord B K₀ K₁)

include hJ hsa hsb

/-- Pair the moving isolated orbit with the unique actual stationary chord. -/
def rigidStripFromPair :
    RigidPair (fun a a' : HamiltonianChord A L₀ L₁ ↦ IsolatedStrip a a')
      (fun b b' : HamiltonianChord B K₀ K₁ ↦ IsolatedStrip b b') (a,b) (a',b') →
    IsolatedStrip (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b') := by
  rintro (⟨u, ⟨hb⟩⟩ | ⟨⟨ha⟩, v⟩)
  · change b = b' at hb
    subst b'
    exact ⟨stationaryRightModuliMap A B P hAform hBform hH hJ a a' b u.val,
      (isOpen_singleton_stationaryRightModuliMap_iff A B P hAform hBform hH hJ a a' b
        (hsb b) u.val).2 u.property⟩
  · change a = a' at ha
    subst a'
    exact ⟨stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a v.val,
      (isOpen_singleton_stationaryLeftModuliMap_iff A B P hAform hBform hH hJ b b' a
        (hsa a) v.val).2 v.property⟩

theorem rigidStripFromPair_injective :
    Injective (rigidStripFromPair A B P hAform hBform hH hJ hsa hsb a a' b b') := by
  intro u v he
  rcases u with ⟨u, ⟨hu⟩⟩ | ⟨⟨hu⟩, u⟩
  · change b = b' at hu
    rcases v with ⟨v, ⟨hv⟩⟩ | ⟨⟨hv⟩, v⟩
    · change b = b' at hv
      subst b'
      have huv : u = v := Subtype.ext
        ((stationaryRightModuliMap_injective A B P hAform hBform hH hJ a a' b)
          (congrArg Subtype.val he))
      subst v
      rfl
    · change a = a' at hv
      subst b'
      subst a'
      exact False.elim (stationary_insertions_disjoint A B P hAform hBform hH hJ a b
        u.val v.val (congrArg Subtype.val he))
  · change a = a' at hu
    rcases v with ⟨v, ⟨hv⟩⟩ | ⟨⟨hv⟩, v⟩
    · change b = b' at hv
      subst a'
      subst b'
      exact False.elim (stationary_insertions_disjoint A B P hAform hBform hH hJ a b
        v.val u.val (congrArg Subtype.val he).symm)
    · change a = a' at hv
      subst a'
      have huv : u = v := Subtype.ext
        ((stationaryLeftModuliMap_injective A B P hAform hBform hH hJ b b' a)
          (congrArg Subtype.val he))
      subst v
      rfl

/-- Every isolated actual product strip has precisely the form constructed
above; the relative-shift exclusion supplies the stationary factor. -/
theorem rigidStripFromPair_surjective :
    Surjective (rigidStripFromPair A B P hAform hBform hH hJ hsa hsb a a' b b') := by
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h u =>
    rcases isolated_strip_one_stationary_factor A B P hAform hBform hH hJ u.val u.property hq with
      ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have he : b' = b := stationaryStrip_endpoints B
        (stripSnd A B P hAform hBform hH hJ u.val) hB
      subst b'
      let v : StripModuli a a' := Quotient.mk (stripTranslation a a')
        ⟨stripFst A B P hAform hBform hH hJ u.val, hA⟩
      have hv : stationaryRightModuliMap A B P hAform hBform hH hJ a a' b v =
          Quotient.mk (stripTranslation _ _) u := by
        apply Quotient.sound
        refine ⟨0, fun s t ↦ ?_⟩
        rw [add_zero]
        exact Prod.ext rfl (hB (stripParameter s, t)).symm
      have hi : IsOpen ({v} : Set (StripModuli a a')) :=
        (isOpen_singleton_stationaryRightModuliMap_iff A B P hAform hBform hH hJ a a' b
          (hsb b) v).1 (by rw [hv]; exact hq)
      exact ⟨.inl (⟨v, hi⟩, ⟨rfl⟩), Subtype.ext hv⟩
    · have he : a' = a := stationaryStrip_endpoints A
        (stripFst A B P hAform hBform hH hJ u.val) hA
      subst a'
      let v : StripModuli b b' := Quotient.mk (stripTranslation b b')
        ⟨stripSnd A B P hAform hBform hH hJ u.val, hB⟩
      have hv : stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a v =
          Quotient.mk (stripTranslation _ _) u := by
        apply Quotient.sound
        refine ⟨0, fun s t ↦ ?_⟩
        rw [add_zero]
        exact Prod.ext (hA (stripParameter s, t)).symm rfl
      have hi : IsOpen ({v} : Set (StripModuli b b')) :=
        (isOpen_singleton_stationaryLeftModuliMap_iff A B P hAform hBform hH hJ b b' a
          (hsa a) v).1 (by rw [hv]; exact hq)
      exact ⟨.inr (⟨rfl⟩, ⟨v, hi⟩), Subtype.ext hv⟩

/-- The geometric isolated-strip equivalence is constructed from the
actual PDE, topology and stationary neighborhoods. -/
def rigidStripEquiv :
    IsolatedStrip (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b') ≃
    RigidPair (fun a a' : HamiltonianChord A L₀ L₁ ↦ IsolatedStrip a a')
      (fun b b' : HamiltonianChord B K₀ K₁ ↦ IsolatedStrip b b') (a,b) (a',b') :=
  (Equiv.ofBijective (rigidStripFromPair A B P hAform hBform hH hJ hsa hsb a a' b b')
    ⟨rigidStripFromPair_injective A B P hAform hBform hH hJ hsa hsb a a' b b',
      rigidStripFromPair_surjective A B P hAform hBform hH hJ hsa hsb a a' b b'⟩).symm

end JainFirst.Floer.SplitProduct
