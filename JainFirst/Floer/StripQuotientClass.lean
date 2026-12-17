module

public import JainFirst.Floer.SignedSquareReparametrization
public import JainFirst.Floer.CompactLengthShiftCore
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.StripClassCore

/-! The integral class of an actual Hamiltonian strip descends to its translation
orbit. The proof uses the fixed full chord paths, with no stationarity assumption. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The native strip class is the signed square class with its two actual sides. -/
theorem Strip.polygonClass_eq_signedSquareClass (u : Strip D input output) :
    u.polygonClass = signedSquareClass (stripLabels L₀ L₁) false true u.map
      u.atLower u.atUpper := by
  unfold Strip.polygonClass signedSquareClass
  congr 3

/-- Any end-fixing longitudinal reparametrization between two actual strips preserves
 their integral labelled class. -/
theorem Strip.polygonClass_eq_of_length_reparam (u v : Strip D input output)
    (r : C(ChordInterval, ChordInterval)) (h₀ : r 0 = 0) (h₁ : r 1 = 1)
    (huv : u.map = v.map.comp (squareLengthReparam r)) : u.polygonClass = v.polygonClass := by
  rw [u.polygonClass_eq_signedSquareClass, v.polygonClass_eq_signedSquareClass]
  have h := signedSquareClass_length_reparam (stripLabels L₀ L₁) false true v.map
    v.atLower v.atUpper r h₀ h₁
  simpa only [← huv] using h

/-- Translation on the infinite strip preserves the class of its compactification. -/
theorem Strip.polygonClass_eq_of_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s, t) = v.map (stripParameter (s + a), t)) :
    u.polygonClass = v.polygonClass := by
  let r : C(ChordInterval, ChordInterval) :=
    ⟨JainFirst.Native.BlockG2.lengthShift a,
      JainFirst.Native.BlockG2.continuous_lengthShift.comp
        (continuous_const.prodMk continuous_id)⟩
  apply u.polygonClass_eq_of_length_reparam v r
    (JainFirst.Native.BlockG2.lengthShift_start a)
    (JainFirst.Native.BlockG2.lengthShift_finish a)
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  change u.map (s, t) = v.map (JainFirst.Native.BlockG2.lengthShift a s, t)
  by_cases h₀ : s = chordStart
  · subst s
    rw [JainFirst.Native.BlockG2.lengthShift_start, u.atOutput, v.atOutput]
  by_cases h₁ : s = chordFinish
  · subst s
    rw [JainFirst.Native.BlockG2.lengthShift_finish, u.atInput, v.atInput]
  have hs : (s : ℝ) ∈ Ioo 0 1 := by
    constructor
    · exact lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm))
    · exact lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))
  rw [← V4.stripParameter_finiteStripParameter s hs,
    JainFirst.Native.BlockG2.lengthShift_stripParameter]
  exact ha (V4.finiteStripParameter s) t

/-- The class is constant on the literal native translation relation. -/
theorem Strip.polygonClass_eq_of_stripTranslation
    (u v : {u : Strip D input output // u.Nonstationary})
    (h : (stripTranslation input output).r u v) : u.val.polygonClass = v.val.polygonClass := by
  obtain ⟨a, ha⟩ := h
  exact u.val.polygonClass_eq_of_translation v.val a ha

/-- The integral labelled class of an unparametrized native Floer strip. -/
def StripModuli.polygonClass (q : StripModuli input output) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  Quotient.lift (fun u : {u : Strip D input output // u.Nonstationary} ↦ u.val.polygonClass)
    (fun u v h ↦ Strip.polygonClass_eq_of_stripTranslation u v h) q

/-- Quotient descent retains the class of each actual strip representative. -/
@[simp] theorem StripModuli.polygonClass_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    StripModuli.polygonClass (Quotient.mk (stripTranslation input output) u : StripModuli input output) =
      u.val.polygonClass := rfl

end JainFirst.Floer
