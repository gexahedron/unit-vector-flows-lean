module

public import JainFirst.Pairwise.NativeWindingReferenceGauge
public import JainFirst.Pairwise.TrineWindingDeformation
public import JainFirst.Pairwise.TrineWindingReferenceGauge

/-! The local winding calculation is identified with the arbitrary-endpoint
native Laurent count. Global references may be restricted separately to either
circle; there is no compatibility condition between their local choices. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators LaurentPolynomial ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights BoundaryWindingParity
open WindingDeformation NativeBoundaryWinding
set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian ε p) (other : Bool)

@[simp] theorem chordUpperAngle_prescribedArcChord (b : Bool) :
    chordUpperAngle D (nativeLabelChord (prescribedArcChord D ε hH other b)) =
      semicirclePoint (2 * Real.pi) b :=
  nativeFirstAngle_globalArcTorusPoint other b

/-- Restrict any global endpoint references to the two ends of either circle. -/
def prescribedAngleReference
    (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (b : Bool) : Path (0 : AddCircle (2 * Real.pi)) (semicirclePoint (2 * Real.pi) b) :=
  (reference (nativeLabelChord (prescribedArcChord D ε hH other b))).cast rfl
    (chordUpperAngle_prescribedArcChord D ε hH other b).symm

/-- The two previously defined windings are the same winding of the same
upper boundary after the literal relabelling of its endpoints. -/
theorem prescribedModuliWinding_eq_native
    (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    prescribedModuliWinding D ε hH other
        (prescribedAngleReference D ε hH other reference) q =
      moduliWinding reference (nativeLabelModuli q) := by
  induction q using Quotient.inductionOn with
  | h u =>
    change boundaryWinding (i := false) (j := true)
      (prescribedAngleReference D ε hH other reference)
        (prescribedStripAnglePath D ε hH other u.val) =
      boundaryWinding reference (stripAnglePath (nativeLabelStrip u.val))
    unfold boundaryWinding closedClass
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    congr 2

/-- The actual quotient weight, with integral winding, agrees under the
native relabelling homeomorphism. -/
theorem nativeLabelFilteredHomeomorph_laurentWeight
    {F : Type} [Field F] (lambda : Fin 3 → Fˣ) (C : ℝ)
    (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (q : TrineLowEnergyIsolated D ε hH C other) :
    moduliLaurentWeight reference lambda
        (nativeLabelFilteredHomeomorph (C * ε) q).val.val =
      LaurentPolynomial.C (trineModuliWeight lambda q.val.val : F) *
        LaurentPolynomial.T (prescribedModuliWinding D ε hH other
          (prescribedAngleReference D ε hH other reference) q.val.val) := by
  unfold moduliLaurentWeight
  change LaurentPolynomial.C (nativeModuliWeight lambda (nativeLabelModuli q.val.val) : F) *
    LaurentPolynomial.T (moduliWinding reference (nativeLabelModuli q.val.val)) = _
  rw [← prescribedModuliWinding_eq_native D ε hH other reference]
  rfl

/-- The complete finite local Laurent count uses exactly the native
global reference paths, through their restrictions to its endpoints. -/
theorem filteredLaurentCount_eq_prescribed
    {F : Type} [Field F] (lambda : Fin 3 → Fˣ) (C : ℝ)
    (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    [Fintype (TrineLowEnergyIsolated D ε hH C other)]
    [Fintype (FilteredIsolatedStrip (C * ε)
      (nativeLabelChord (prescribedArcChord D ε hH other true))
      (nativeLabelChord (prescribedArcChord D ε hH other false)))] :
    filteredLaurentCount
        (input := nativeLabelChord (prescribedArcChord D ε hH other true))
        (output := nativeLabelChord (prescribedArcChord D ε hH other false)) reference lambda (C * ε) =
      prescribedLaurentCount D ε hH other
        (prescribedAngleReference D ε hH other reference) lambda C := by
  rw [filteredLaurentCount_eq_sum]
  let e := (nativeLabelFilteredHomeomorph
    (x := prescribedArcChord D ε hH other true)
    (y := prescribedArcChord D ε hH other false) (C * ε)).toEquiv
  rw [← e.sum_comp (fun q ↦ moduliLaurentWeight reference lambda q.val.val)]
  apply Finset.sum_congr rfl
  intro q _
  exact nativeLabelFilteredHomeomorph_laurentWeight D ε hH other lambda C reference q

/-- One sufficiently small threshold works for every global choice of
endpoint references. The linear coefficient is the actual native arc unit. -/
theorem exists_scaledTrine_native_firstJet_count
    {F : Type} [Field F] [CharP F 2] (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K,
      ∀ w : TangentSpace (ModelWithCorners.prod (𝓡 2)
        (ModelWithCorners.prod (𝓡 2) (𝓡 2))) p,
      D.complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
    (C : ℝ) (hC : 2 ≤ C) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀), ∀ other : Bool,
      ∃ e : Bool ≃ FilteredIsolatedStrip (C * ε)
          (nativeLabelChord (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other true))
          (nativeLabelChord (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other false)),
        letI := Fintype.ofEquiv Bool e
        ∀ reference : ∀ x : HamiltonianChord (D.scaleHamiltonian ε)
            (nativeLabels false) (nativeLabels true),
          Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle (D.scaleHamiltonian ε) x),
        firstJet (filteredLaurentCount
          (input := nativeLabelChord (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other true))
          (output := nativeLabelChord (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other false)) reference lambda (C * ε)) =
          (⟨0, (globalArcWeight lambda other false ε hε.1 : F)⟩ : DualNumber F) := by
  obtain ⟨δ, hδ, hcount⟩ := exists_scaledTrine_firstJet_count lambda D hH hK hinter hJ C hC
    (semicircleReference (2 * Real.pi))
  refine ⟨δ, hδ, ?_⟩
  intro ε hε other
  obtain ⟨e, he⟩ := hcount ε hε other
  let e' := e.trans (nativeLabelFilteredHomeomorph (C * ε)).toEquiv
  refine ⟨e', ?_⟩
  let := Fintype.ofEquiv Bool e
  let := Fintype.ofEquiv Bool e'
  intro reference
  have hz : (∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
      (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
      (trineModuliWeight lambda q.val.val : F)) = 0 := by
    simpa only [prescribedLaurentCount, firstJet_windingCount_fst, TrivSqZeroExt.fst_mk]
      using congrArg (fun z : DualNumber F ↦ z.fst) he
  rw [filteredLaurentCount_eq_prescribed]
  rw [firstJet_prescribedLaurentCount_reference_independent
    (D.scaleHamiltonian ε) ε (scaleHamiltonian_trine_hamiltonian D hH ε) other
    (semicircleReference (2 * Real.pi)) _ lambda C hz]
  exact he

end JainFirst.Pairwise.TrineAmbient
