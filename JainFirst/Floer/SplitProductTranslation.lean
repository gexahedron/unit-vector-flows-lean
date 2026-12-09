module

public import JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SplitProductProjection

/-! The product's actual translation quotient uses one common shift in both
factors. Quotienting each factor independently would lose a relative shift when
both factors move. No rigid-space correspondence is asserted here. -/

public noncomputable section

open Function Set TauCeti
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

/-- Two genuine factor solutions, with at least one nonstationary factor. -/
abbrev NonstationaryPair (a a' : HamiltonianChord A L₀ L₁)
    (b b' : HamiltonianChord B K₀ K₁) :=
  {uv : Strip A a a' × Strip B b b' // uv.1.Nonstationary ∨ uv.2.Nonstationary}

/-- The two factors are translated by the same real number. -/
def pairedStripTranslation (a a' : HamiltonianChord A L₀ L₁)
    (b b' : HamiltonianChord B K₀ K₁) : Setoid (NonstationaryPair A B a a' b b') where
  r u v := ∃ shift : ℝ,
    (∀ (s : ℝ) (t : ChordInterval),
      u.val.1.map (stripParameter s, t) = v.val.1.map (stripParameter (s + shift), t)) ∧
    (∀ (s : ℝ) (t : ChordInterval),
      u.val.2.map (stripParameter s, t) = v.val.2.map (stripParameter (s + shift), t))
  iseqv := by
    refine ⟨fun u ↦ ⟨0, (fun s t ↦ by rw [add_zero]),
      fun s t ↦ by rw [add_zero]⟩, ?_, ?_⟩
    · rintro u v ⟨a, ha, hb⟩
      exact ⟨-a, (fun s t ↦ by simpa only [neg_add_cancel_right] using (ha (s + -a) t).symm),
        fun s t ↦ by simpa only [neg_add_cancel_right] using (hb (s + -a) t).symm⟩
    · rintro u v w ⟨a, ha, hb⟩ ⟨b, hc, hd⟩
      exact ⟨a + b,
        (fun s t ↦ (ha s t).trans (by rw [← add_assoc]; exact hc (s + a) t)),
        fun s t ↦ (hb s t).trans (by rw [← add_assoc]; exact hd (s + a) t)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {x y : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)}

/-- A product solution moves precisely when at least one projection moves. -/
theorem strip_nonstationary_iff_projections (u : Strip P x y) :
    u.Nonstationary ↔ (stripFst A B P hAform hBform hH hJ u).Nonstationary ∨
      (stripSnd A B P hAform hBform hH hJ u).Nonstationary := by
  classical
  constructor
  · rintro ⟨s, s', t, h⟩
    by_cases hf : (u.map (stripParameter s, t)).1 ≠ (u.map (stripParameter s', t)).1
    · exact Or.inl ⟨s, s', t, hf⟩
    · exact Or.inr ⟨s, s', t, fun hs ↦ h (Prod.ext (not_ne_iff.mp hf) hs)⟩
  · rintro (⟨s, s', t, h⟩ | ⟨s, s', t, h⟩)
    · exact ⟨s, s', t, fun he ↦ h (congrArg Prod.fst he)⟩
    · exact ⟨s, s', t, fun he ↦ h (congrArg Prod.snd he)⟩

/-- Restrict the actual strip equivalence to its nonstationary carrier. -/
def nonstationaryStripEquiv : {u : Strip P x y // u.Nonstationary} ≃
    NonstationaryPair A B
      (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y)
      (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y) :=
  (stripEquiv A B P hAform hBform hH hJ).subtypeEquiv
    (strip_nonstationary_iff_projections A B P hAform hBform hH hJ)

/-- The native relation is exactly simultaneous factor translation, with the
same shift parameter on both component maps. -/
theorem stripTranslation_iff_paired (u v : {u : Strip P x y // u.Nonstationary}) :
    (stripTranslation x y).r u v ↔
      (pairedStripTranslation A B
        (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y)
        (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y)).r
        (nonstationaryStripEquiv A B P hAform hBform hH hJ u)
        (nonstationaryStripEquiv A B P hAform hBform hH hJ v) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (fun s t ↦ congrArg Prod.fst (ha s t)),
      fun s t ↦ congrArg Prod.snd (ha s t)⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, fun s t ↦ Prod.ext (ha s t) (hb s t)⟩

/-- The genuine unparametrized product carrier is the quotient of its factor
solutions by simultaneous translation. -/
def stripModuliEquiv : StripModuli x y ≃
    Quotient (pairedStripTranslation A B
      (chordFst A B P hAform hBform hH x) (chordFst A B P hAform hBform hH y)
      (chordSnd A B P hAform hBform hH x) (chordSnd A B P hAform hBform hH y)) := by
  unfold StripModuli
  exact Quotient.congr (nonstationaryStripEquiv A B P hAform hBform hH hJ (x := x) (y := y))
    (stripTranslation_iff_paired A B P hAform hBform hH hJ)

end JainFirst.Floer.SplitProduct
