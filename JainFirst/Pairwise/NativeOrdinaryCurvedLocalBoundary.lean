module

public import JainFirst.Pairwise.NativeOrdinaryCurvedParity
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials
public import JainFirst.Pairwise.TrineHeightCriticalWeight
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Pairwise.NativeCoefficientAssembly
import all JainFirst.Pairwise.NativeCoefficientModuli
import all JainFirst.Pairwise.TrineHeightChainIndex
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.StripQuotientClass

/-!
# Four diagonal classwise compactification families suffice for the base square

The four Boolean labels exhaust the Hamiltonian chords of the unchanged
height datum. Every rigid carrier below is a whole native isolated fibre;
every disc carrier is a whole frozen determinant-Maslov-two evaluation fibre
at the physical chord endpoint. The original polygon class and its native
character determine all boundary coefficients.

The interior is a subtype of the original native translation quotient,
with its inherited topology. Its index-two predicate uses an actual
certified weighted spatial derivative at the retained weight. The same
original packet's finite-chain identity proves that every certified actual
index realization of the same orbit has the same integer. No new weight,
small-weight cap, index assignment, or coefficient field is selected.

Only the four diagonal endpoint pairs require compactification families,
each over all original integral classes. The existing native support
theorem proves that all off-diagonal entries of the matrix square vanish.
This algebraic support reduction does not discard any broken strip or
disc from the geometric boundary of a diagonal fibre. Compactification,
its exact boundary coverage, and its topology remain geometric inputs;
this module constructs none of them.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators Classical ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCurvedLocal

open Floer Floer.V4 Floer.SplitProduct TrineAmbient TrineReindex
open NativeBaseStage NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (a : JainFirst.Analysis.HilbertParameters)

/-- The four actual native chord paths of this unchanged height datum. -/
abbrev chord (x : Bool × Bool) := nativeHeightFourChord ε (F.data a) (F.height a) x

/-- These labels exhaust the entire original Hamiltonian chord carrier. -/
def chordEquiv (hε : 0 < ε) (hπ : ε < Real.pi) :
    Bool × Bool ≃ HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true) :=
  nativeHeightFourChordEquiv ε (F.data a) (F.height a) hε hπ

/-- A finite structure on the whole chord carrier, using its proved four-label equivalence. -/
@[instance_reducible] def chordFintype (hε : 0 < ε) (hπ : ε < Real.pi) :
    Fintype (HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)) :=
  Fintype.ofEquiv (Bool × Bool) (chordEquiv F a hε hπ)

/-- The same chord in the physical trine/equator notation, with the same path. -/
abbrev physicalChord (x : Bool × Bool) := nativeLabelChordEquiv.symm (chord F a x)

/-- The identity on physical maps preserves the original translation topology. -/
def physicalModuliHomeomorph (input output : Bool × Bool) :
    StripModuli (physicalChord F a input) (physicalChord F a output) ≃ₜ
      StripModuli (chord F a input) (chord F a output) :=
  nativeLabelModuliHomeomorph

/-- Every isolated orbit is retained, independently of any coefficient support. -/
abbrev Rigid (input output : Bool × Bool) := IsolatedStrip (chord F a input) (chord F a output)

variable {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)

/-- Finiteness of every complete native fibre is already in this same packet. -/
@[instance_reducible] def rigidFintype
    (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)) :
    Fintype (IsolatedStrip input output) := by
  have hFinite : Finite (IsolatedStrip input output) := by
    obtain ⟨_, _, _, _, _, _, _, hFinite, _⟩ := hPacket
    exact hFinite input output
  letI := hFinite
  exact Fintype.ofFinite _

/-- The actual lower endpoint of the same full chord. -/
def lowerPoint (input : Bool × Bool) : globalTrine :=
  ⟨(physicalChord F a input).val chordStart, (physicalChord F a input).property.1⟩

/-- The actual upper endpoint of the same full chord. -/
def upperPoint (input : Bool × Bool) : globalEquators :=
  ⟨(physicalChord F a input).val chordFinish, (physicalChord F a input).property.2.1⟩

/-- The whole lower evaluation fibre at the actual frozen time-zero structure. -/
abbrev LowerDisc (input : Bool × Bool) :=
  MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 0)
    (trineNativeBoundaryMaslov false) (lowerPoint F a input)

/-- The whole upper evaluation fibre at the actual frozen time-one structure. -/
abbrev UpperDisc (input : Bool × Bool) :=
  MaslovTwoEvaluationFiber ((F.data a).complexStructure.freezeSmooth 1)
    (trineNativeBoundaryMaslov true) (upperPoint F a input)

local instance localCurvedLowerFintype (input : Bool × Bool) : Fintype (LowerDisc F a input) :=
  Fintype.ofFinite _

local instance localCurvedUpperFintype (input : Bool × Bool) : Fintype (UpperDisc F a input) :=
  Fintype.ofFinite _

/-- The original integral two-label class group, before choosing coefficient units. -/
abbrev OriginalClass := PolygonClass (TopCat.of TrineProduct) nativeLabels

/-- All composable isolated pairs and both full diagonal disc fibres. -/
abbrev Boundary (input output : Bool × Bool) :=
  NativeOrdinaryCurvedAlgebra.Boundary (Rigid F a) (LowerDisc F a) (UpperDisc F a) input output

/-- The original pair sum or actual physical disc insertion with its boundary label. -/
def boundaryClass {input output : Bool × Bool} (b : Boundary F a input output) : OriginalClass :=
  match b with
  | Sum.inl b => b.2.1.val.polygonClass + b.2.2.val.polygonClass
  | Sum.inr d => match d.val with
    | Sum.inl d => PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels false
        (trinePhysicalDiscClassToNative false d.1.val)
    | Sum.inr d => PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels true
        (trinePhysicalDiscClassToNative true d.1.val)

variable {K : Type} [Field K] (lambda : Fin 3 → Kˣ)

/-- The already constructed native coefficient on the entire isolated orbit. -/
def stripCoefficient {input output : Bool × Bool} (q : Rigid F a input output) : K :=
  (nativeModuliWeight lambda q.val : K)

/-- The lower physical brane evaluation on the actual relative disc class. -/
def lowerCoefficient (input : Bool × Bool) (d : LowerDisc F a input) : K :=
  (Additive.toMul (α := Kˣ) ((NativeHeightTrine.boundaryBranes lambda false).evaluate d.1.val) : K)

/-- The upper physical brane evaluation on the actual relative disc class. -/
def upperCoefficient (input : Bool × Bool) (d : UpperDisc F a input) : K :=
  (Additive.toMul (α := Kˣ) ((NativeHeightTrine.boundaryBranes lambda true).evaluate d.1.val) : K)

/-- Products on broken pairs and the original brane weights on disc faces. -/
def boundaryWeight {input output : Bool × Bool} (b : Boundary F a input output) : K :=
  NativeOrdinaryCurvedAlgebra.boundaryWeight (Rigid F a) (LowerDisc F a) (UpperDisc F a)
    (stripCoefficient F a lambda) (lowerCoefficient F a lambda) (upperCoefficient F a lambda) b

/-- The existing native character of the original integral class. -/
def evaluateClass (B : OriginalClass) : K := (nativePolygonWeight lambda B : K)

/-- Exact class attachment determines each coefficient; no weight identity is assumed. -/
theorem boundaryWeight_eq_evaluateClass {input output : Bool × Bool}
    (b : Boundary F a input output) :
    boundaryWeight F a lambda b = evaluateClass lambda (boundaryClass F a b) := by
  rcases b with b | ⟨d, _hdiag⟩
  · change (nativePolygonWeight lambda b.2.1.val.polygonClass : K) *
        (nativePolygonWeight lambda b.2.2.val.polygonClass : K) =
      (nativePolygonWeight lambda (b.2.1.val.polygonClass + b.2.2.val.polygonClass) : K)
    rw [nativePolygonWeight_add, Units.val_mul]
  · cases d with
    | inl d =>
        change (Additive.toMul (α := Kˣ) ((NativeHeightTrine.boundaryBranes lambda false).evaluate d.1.val) : K) =
          (nativePolygonWeight lambda (PolygonClass.disc (X := TopCat.of TrineProduct)
            nativeLabels false (trinePhysicalDiscClassToNative false d.1.val)) : K)
        have hEvaluate :
            Additive.toMul (α := Kˣ)
              ((NativeHeightTrine.boundaryBranes lambda false).evaluate d.1.val) =
              trineNativeBoundaryWeight lambda false d.1.val :=
          NativeHeightTrine.boundaryBranes_evaluate lambda false d.1.val
        have hClass : trineNativeBoundaryWeight lambda false d.1.val =
            nativePolygonWeight lambda (PolygonClass.disc (X := TopCat.of TrineProduct)
              nativeLabels false (trinePhysicalDiscClassToNative false d.1.val)) :=
          congrArg (nativePolygonWeight lambda) (trineGlobalClassToNative_disc false d.1.val)
        exact congrArg (fun z : Kˣ ↦ (z : K)) (hEvaluate.trans hClass)
    | inr d =>
        change (Additive.toMul (α := Kˣ) ((NativeHeightTrine.boundaryBranes lambda true).evaluate d.1.val) : K) =
          (nativePolygonWeight lambda (PolygonClass.disc (X := TopCat.of TrineProduct)
            nativeLabels true (trinePhysicalDiscClassToNative true d.1.val)) : K)
        have hEvaluate :
            Additive.toMul (α := Kˣ)
              ((NativeHeightTrine.boundaryBranes lambda true).evaluate d.1.val) =
              trineNativeBoundaryWeight lambda true d.1.val :=
          NativeHeightTrine.boundaryBranes_evaluate lambda true d.1.val
        have hClass : trineNativeBoundaryWeight lambda true d.1.val =
            nativePolygonWeight lambda (PolygonClass.disc (X := TopCat.of TrineProduct)
              nativeLabels true (trinePhysicalDiscClassToNative true d.1.val)) :=
          congrArg (nativePolygonWeight lambda) (trineGlobalClassToNative_disc true d.1.val)
        exact congrArg (fun z : Kˣ ↦ (z : K)) (hEvaluate.trans hClass)

/-- The original native four-chord matrix on the whole packet's finite fibres. -/
def countMatrix : Matrix (Bool × Bool) (Bool × Bool) K := by
  letI := rigidFintype F a hPacket
  exact nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda

/-- The generic boundary algebra reads exactly the existing native count matrix. -/
theorem matrix_eq_original :
    letI := rigidFintype F a hPacket
    NativeOrdinaryCurvedAlgebra.matrix (Rigid F a) (stripCoefficient F a lambda) =
      countMatrix F a hPacket lambda := rfl

/-- The full lower potential with the original physical brane. -/
def lowerPotential (input : Bool × Bool) : K :=
  discPotential ((F.data a).complexStructure.freezeSmooth 0)
    (NativeHeightTrine.boundaryBranes lambda false) (trineNativeBoundaryMaslov false)
    (lowerPoint F a input)

/-- The full upper potential with the original physical brane. -/
def upperPotential (input : Bool × Bool) : K :=
  discPotential ((F.data a).complexStructure.freezeSmooth 1)
    (NativeHeightTrine.boundaryBranes lambda true) (trineNativeBoundaryMaslov true)
    (upperPoint F a input)

/-- The entire lower boundary count is the actual disc potential. -/
theorem sum_lowerCoefficient (input : Bool × Bool) :
    (∑ d : LowerDisc F a input, lowerCoefficient F a lambda input d) =
      lowerPotential F a lambda input := rfl

/-- The entire upper boundary count is the actual disc potential. -/
theorem sum_upperCoefficient (input : Bool × Bool) :
    (∑ d : UpperDisc F a input, upperCoefficient F a lambda input d) =
      upperPotential F a lambda input := rfl

omit [Field K] in
include hPacket in
/-- The same packet compares actual certified indices on any two representatives
of one physical translation orbit, even with different certified transports. -/
theorem retainedIndex_eq_of_same_orbit
    {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
    (u v : {u : Strip (F.data a) input output // u.Nonstationary})
    (T : StripProductTransport (trineSpatialIndexedMap u.val.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.val.map))
    (hT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.val.map) i) (T.coords i).matrix)
    (hS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.val.map) i) (S.coords i).matrix)
    {m n : ℤ} (hm : TrineSpatialSectionHasIndex u.val T δ m)
    (hn : TrineSpatialSectionHasIndex v.val S δ n)
    (horbit : Quotient.mk (stripTranslation input output) u =
      Quotient.mk (stripTranslation input output) v) : m = n := by
  obtain ⟨_, _, _, _, _, hAdd, _⟩ := hPacket
  have hClass : u.val.polygonClass = v.val.polygonClass :=
    congrArg (fun q : StripModuli input output ↦ q.polygonClass) horbit
  have h := hAdd input output u.val T m hT hm 0
    (fun _ : Fin 1 ↦ input) (fun _ : Fin 1 ↦ output)
    (fun _ : Fin 1 ↦ v.val) (fun _ : Fin 1 ↦ S) (fun _ : Fin 1 ↦ n)
    (fun _ ↦ hS) (fun _ ↦ hn) rfl (fun i ↦ Fin.elim0 i) rfl (by
      change u.val.polygonClass = ∑ _i : Fin 1, v.val.polygonClass
      simpa only [Fin.sum_univ_one] using hClass)
  change m = ∑ _i : Fin 1, n at h
  simpa only [Fin.sum_univ_one] using h

/-- Index two is certified by an actual spatial derivative at the retained
weight, on a representative of this original native orbit. -/
def HasRetainedIndexTwo (δ : ℝ) {input output : Bool × Bool}
    (q : StripModuli (chord F a input) (chord F a output)) : Prop :=
  ∃ (u : {u : Strip (F.data a) (physicalChord F a input) (physicalChord F a output) //
      u.Nonstationary}) (T : StripProductTransport (trineSpatialIndexedMap u.val.map)),
    physicalModuliHomeomorph F a input output (Quotient.mk _ u) = q ∧
    (∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.val.map) i) (T.coords i).matrix) ∧
    TrineSpatialSectionHasIndex u.val T δ 2

omit [Field K] in
include hPacket in
/-- Every certified actual index realization reads the same predicate.
Thus neither a representative nor a transport can select a favourable integer. -/
theorem hasRetainedIndexTwo_mk_iff {input output : Bool × Bool}
    (u : {u : Strip (F.data a) (physicalChord F a input) (physicalChord F a output) //
      u.Nonstationary}) (T : StripProductTransport (trineSpatialIndexedMap u.val.map))
    (hT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.val.map) i) (T.coords i).matrix)
    {m : ℤ} (hm : TrineSpatialSectionHasIndex u.val T δ m) :
    HasRetainedIndexTwo F a δ
      (physicalModuliHomeomorph F a input output (Quotient.mk _ u)) ↔ m = 2 := by
  constructor
  · rintro ⟨v, S, hv, hS, htwo⟩
    exact (retainedIndex_eq_of_same_orbit F a hPacket v u S T hS hT htwo hm
      ((physicalModuliHomeomorph F a input output).injective hv)).symm
  · intro hmTwo
    exact ⟨u, T, rfl, hT, hmTwo ▸ hm⟩

/-- The actual index-two original quotient class, carrying its inherited topology. -/
abbrev IndexTwoClassInterior (δ : ℝ) (input output : Bool × Bool) (B : OriginalClass) :=
  {q : StripModuli (chord F a input) (chord F a output) //
    q.polygonClass = B ∧ HasRetainedIndexTwo F a δ q}

/-- Four diagonal classwise compactification families, each over all original
integral classes, with the complete labelled boundary list and actual
class/index interior topology. -/
def DiagonalCompactification (δ : ℝ) : Prop :=
  ∀ input : Bool × Bool,
    PSS.BoundaryCompactification (IndexTwoClassInterior F a δ input input)
      (boundaryClass F a (input := input) (output := input))

/-- Native parity and free reversal force all off-diagonal square entries
to vanish, without a geometric boundary assumption or a truncated fibre. -/
theorem matrix_square_offDiagonal_eq_zero [CharP K 2] (output input : Bool × Bool)
    (hne : output ≠ input) :
    (countMatrix F a hPacket lambda * countMatrix F a hPacket lambda) output input = 0 := by
  let _ := rigidFintype F a hPacket
  have hParity :
      ∀ (input output : HamiltonianChord (F.data a)
          (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
        trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
          trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hParity, _⟩ := hPacket
    exact hParity
  have hSupport (y x : Bool × Bool) (h : y ≠ (!x.1, x.2)) :
      countMatrix F a hPacket lambda y x = 0 :=
    nativeHeightFiniteMatrix_support ε (F.data a) (F.height a) (F.antipode a)
      hε hπ hParity lambda y x h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro middle _hm
  by_cases hm : middle = (!input.1, input.2)
  · subst middle
    rw [hSupport output (!input.1, input.2) (by simpa only [Bool.not_not] using hne), zero_mul]
  · rw [hSupport middle input hm, mul_zero]

/-- Standard one-manifold parity for every class in the four complete diagonal
families, together with native support, gives the original local curved matrix identity. -/
theorem matrix_square_eq_diagonal_of_compactification [CharP K 2]
    (hcompact : DiagonalCompactification F a δ) :
    countMatrix F a hPacket lambda * countMatrix F a hPacket lambda =
      Matrix.diagonal (fun input ↦ lowerPotential F a lambda input + upperPotential F a lambda input) := by
  let _ := rigidFintype F a hPacket
  ext output input
  by_cases h : input = output
  · subst output
    let _ : Decidable (input = input) := Classical.propDecidable _
    have hz : (∑ b : Boundary F a input input, boundaryWeight F a lambda b) = 0 := by
      simp_rw [boundaryWeight_eq_evaluateClass]
      exact NativeOrdinaryCurvedParity.sum_eq_zero_of_compactification
        (IndexTwoClassInterior F a δ input input) (boundaryClass F a)
        (evaluateClass lambda) (hcompact input)
    have he := NativeOrdinaryCurvedAlgebra.matrix_square_entry_of_boundary_zero
      (Rigid F a) (LowerDisc F a) (UpperDisc F a) (stripCoefficient F a lambda)
      (lowerCoefficient F a lambda) (upperCoefficient F a lambda) input input hz
    rw [Matrix.diagonal_apply_eq]
    rw [ite_eq_left (rfl : input = input)] at he
    simpa only [matrix_eq_original F a hPacket lambda, sum_lowerCoefficient,
      sum_upperCoefficient] using he
  · rw [matrix_square_offDiagonal_eq_zero F a hPacket lambda output input (Ne.symm h)]
    simp [Matrix.diagonal, Ne.symm h]

/-- The existing full physical potentials cancel for the same reciprocal
circulation units, so the actual local native matrix squares to zero. -/
theorem matrix_square_eq_zero_of_compactification [CharP K 2]
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0)
    (hcompact : DiagonalCompactification F a δ) :
    countMatrix F a hPacket lambda * countMatrix F a hPacket lambda = 0 := by
  rw [matrix_square_eq_diagonal_of_compactification F a hPacket lambda hcompact]
  have hpot : (fun input ↦ lowerPotential F a lambda input + upperPotential F a lambda input) = 0 := by
    funext input
    exact NativeHeightTrine.selectedBoundaryPotentials_cancel F a lambda hflow
      (lowerPoint F a input) (upperPoint F a input)
  rw [hpot]
  change Matrix.diagonal (fun _ : Bool × Bool => (0 : K)) = 0
  exact Matrix.diagonal_zero

/-- The established native semilinear cancellation now gives zero on every
whole local fibre. Its field automorphism remains an explicit hypothesis. -/
theorem count_eq_zero_of_compactification [CharP K 2]
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0)
    (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hcompact : DiagonalCompactification F a δ)
    (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)) :
    letI := rigidFintype F a hPacket
    (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  let _ := rigidFintype F a hPacket
  have hParity :
      ∀ (input output : HamiltonianChord (F.data a)
          (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
        trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
          trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hParity, _⟩ := hPacket
    exact hParity
  exact nativeHeightFinite_count_eq_zero ε (F.data a) (F.height a) (F.antipode a) (F.swap a)
    hε hπ hParity lambda σ hσ
    (matrix_square_eq_zero_of_compactification F a hPacket lambda hflow hcompact) input output

end JainFirst.Pairwise.NativeOrdinaryCurvedLocal
