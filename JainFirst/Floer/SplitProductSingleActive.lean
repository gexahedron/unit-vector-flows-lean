module

public import JainFirst.Floer.SplitProductTranslation
public import JainFirst.Floer.HamiltonianStationaryStrip
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductTranslation

/-! The actual simultaneous translation quotient with one stationary factor is
the moving factor's quotient, together with equality of the other two chords.
This does not assert that every rigid product strip has this form: that remains
the regularity and index argument. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB)
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  (a a' : HamiltonianChord A L₀ L₁) (b b' : HamiltonianChord B K₀ K₁)

/-- The actual first-moving, second-stationary solution locus. -/
abbrev LeftActivePair :=
  {uv : Strip A a a' × Strip B b b' // uv.1.Nonstationary ∧ StationaryStrip B uv.2}

/-- The actual first-stationary, second-moving solution locus. -/
abbrev RightActivePair :=
  {uv : Strip A a a' × Strip B b b' // StationaryStrip A uv.1 ∧ uv.2.Nonstationary}

/-- Restrict the common-shift relation to the first-moving locus. -/
def leftActiveTranslation : Setoid (LeftActivePair A B a a' b b') :=
  (pairedStripTranslation A B a a' b b').comap
    (fun uv ↦ ⟨uv.val, Or.inl uv.property.1⟩)

/-- Restrict the common-shift relation to the second-moving locus. -/
def rightActiveTranslation : Setoid (RightActivePair A B a a' b b') :=
  (pairedStripTranslation A B a a' b b').comap
    (fun uv ↦ ⟨uv.val, Or.inr uv.property.2⟩)

/-- The inactive actual solution contributes its endpoint equality, and no
additional quotient parameter or multiplicity. -/
def leftActiveModuliEquiv : Quotient (leftActiveTranslation A B a a' b b') ≃
    StripModuli a a' × PLift (b = b') := by
  classical
  by_cases hb : b = b'
  · subst b'
    let e : LeftActivePair A B a a' b b ≃ {u : Strip A a a' // u.Nonstationary} :=
      { toFun := fun uv ↦ ⟨uv.val.1, uv.property.1⟩
        invFun := fun u ↦ ⟨(u.val, chordStationaryStrip B b),
          u.property, chordStationaryStrip_stationary B b⟩
        left_inv := fun uv ↦ Subtype.ext (Prod.ext rfl
          (chordStationaryStrip_unique B b uv.val.2 uv.property.2).symm)
        right_inv := fun _ ↦ rfl }
    have he (u v : LeftActivePair A B a a' b b) :
        (leftActiveTranslation A B a a' b b).r u v ↔
          (stripTranslation a a').r (e u) (e v) := by
      constructor
      · rintro ⟨shift, ha, _⟩
        exact ⟨shift, ha⟩
      · rintro ⟨shift, ha⟩
        exact ⟨shift, ha, fun s t ↦
          (u.property.2 (stripParameter s, t)).trans
            (v.property.2 (stripParameter (s + shift), t)).symm⟩
    refine (Quotient.congr e he).trans ?_
    exact
      { toFun := fun q ↦ (q, ⟨rfl⟩)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · letI : IsEmpty (LeftActivePair A B a a' b b') :=
      ⟨fun uv ↦ hb (stationaryStrip_endpoints B uv.val.2 uv.property.2).symm⟩
    letI : IsEmpty (PLift (b = b')) := ⟨fun h ↦ hb h.down⟩
    exact Equiv.equivOfIsEmpty _ _

/-- The same exact quotient correspondence with the second factor moving. -/
def rightActiveModuliEquiv : Quotient (rightActiveTranslation A B a a' b b') ≃
    PLift (a = a') × StripModuli b b' := by
  classical
  by_cases ha : a = a'
  · subst a'
    let e : RightActivePair A B a a b b' ≃ {u : Strip B b b' // u.Nonstationary} :=
      { toFun := fun uv ↦ ⟨uv.val.2, uv.property.2⟩
        invFun := fun v ↦ ⟨(chordStationaryStrip A a, v.val),
          chordStationaryStrip_stationary A a, v.property⟩
        left_inv := fun uv ↦ Subtype.ext (Prod.ext
          (chordStationaryStrip_unique A a uv.val.1 uv.property.1).symm rfl)
        right_inv := fun _ ↦ rfl }
    have he (u v : RightActivePair A B a a b b') :
        (rightActiveTranslation A B a a b b').r u v ↔
          (stripTranslation b b').r (e u) (e v) := by
      constructor
      · rintro ⟨shift, _, hb⟩
        exact ⟨shift, hb⟩
      · rintro ⟨shift, hb⟩
        exact ⟨shift, (fun s t ↦
          (u.property.1 (stripParameter s, t)).trans
            (v.property.1 (stripParameter (s + shift), t)).symm), hb⟩
    refine (Quotient.congr e he).trans ?_
    exact
      { toFun := fun q ↦ (⟨rfl⟩, q)
        invFun := Prod.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · letI : IsEmpty (RightActivePair A B a a' b b') :=
      ⟨fun uv ↦ ha (stationaryStrip_endpoints A uv.val.1 uv.property.1).symm⟩
    letI : IsEmpty (PLift (a = a')) := ⟨fun h ↦ ha h.down⟩
    exact Equiv.equivOfIsEmpty _ _

end JainFirst.Floer.SplitProduct
