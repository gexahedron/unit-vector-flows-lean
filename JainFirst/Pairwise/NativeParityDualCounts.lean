module

public import JainFirst.Pairwise.ParityDualCounts
public import JainFirst.Pairwise.NativeBoundaryWinding
public import JainFirst.Pairwise.TrineLowEnergyIsolatedCounts

/-!
# Direct parity weights on native strip classes

The coefficient of each actual strip is its native polygon weight times
`1 + ε` when its actual upper boundary has odd winding. The construction
descends to the original translation quotient and multiplies under the
usual boundary and class addition rules. The two coefficients of a finite
count are exactly the existing unmarked and odd counts. The already
computed local isolated fibres consequently have dual count `ε * c`,
where `c` is the native weight of either semicircle.

No Laurent-valued boundary identity or additional moduli space is assumed.
The geometric compactification and ordinary finite boundary identity are
separate inputs to the matrix consequences in `ParityDualCounts`.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeBoundaryWinding

open Floer Floer.SplitProduct NativeTorusWeights TrineAmbient BoundaryWindingParity

set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
  (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
    Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
  {F : Type} [Field F] (lambda : Fin 3 → Fˣ)

/-- The native coefficient with the parity of the actual upper boundary. -/
def stripParityWeight (u : Strip D input output) : DualNumber F :=
  ParityDualCounts.weight (nativeStripWeight lambda u : F)
    (oddMark reference (stripAnglePath u))

/-- The same coefficient on the original native translation quotient. -/
def moduliParityWeight (q : StripModuli input output) : DualNumber F :=
  ParityDualCounts.weight (nativeModuliWeight lambda q : F) (moduliOddMark reference q)

@[simp] theorem moduliParityWeight_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    moduliParityWeight reference lambda (Quotient.mk (stripTranslation input output) u) =
      stripParityWeight reference lambda u.val := rfl

/-- Actual boundary concatenation and actual polygon-class addition imply
multiplication of the direct dual-number weights. -/
theorem stripParityWeight_mul_of_boundary_homotopy [CharP F 2]
    {x y z : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D x y) (v : Strip D y z) (w : Strip D x z)
    (hpath : (stripAnglePath w).Homotopic ((stripAnglePath v).trans (stripAnglePath u)))
    (hclass : w.polygonClass = v.polygonClass + u.polygonClass) :
    stripParityWeight reference lambda w =
      stripParityWeight reference lambda v * stripParityWeight reference lambda u := by
  unfold stripParityWeight
  rw [oddMark_homotopic reference hpath, oddMark_trans]
  have hc : nativeStripWeight lambda w = nativeStripWeight lambda v * nativeStripWeight lambda u := by
    unfold nativeStripWeight
    rw [hclass, nativePolygonWeight_add]
  rw [hc, Units.val_mul, ParityDualCounts.weight_mul]

/-- The finite ordinary isolated count, using direct dual-number coefficients. -/
def isolatedParityCount [Fintype (IsolatedStrip input output)] : DualNumber F :=
  ParityDualCounts.count
    (fun q : IsolatedStrip input output ↦ (nativeModuliWeight lambda q.val : F))
    (fun q ↦ moduliOddMark reference q.val)

/-- The same finite count on the actual isolated energy window. -/
def filteredParityCount (B : ℝ) [Fintype (FilteredIsolatedStrip B input output)] : DualNumber F :=
  ParityDualCounts.count
    (fun q : FilteredIsolatedStrip B input output ↦ (nativeModuliWeight lambda q.val.val : F))
    (fun q ↦ moduliOddMark reference q.val.val)

/-- This is literally the sum of the quotient-descended native weights. -/
theorem isolatedParityCount_eq_sum [Fintype (IsolatedStrip input output)] :
    isolatedParityCount (input := input) (output := output) reference lambda =
      ∑ q : IsolatedStrip input output, moduliParityWeight reference lambda q.val := rfl

/-- The filtered count also sums the weights on the unchanged native carrier. -/
theorem filteredParityCount_eq_sum (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)] :
    filteredParityCount (input := input) (output := output) reference lambda B =
      ∑ q : FilteredIsolatedStrip B input output, moduliParityWeight reference lambda q.val.val := rfl

/-- The constant coefficient is the complete actual unmarked count. -/
theorem isolatedParityCount_fst [Fintype (IsolatedStrip input output)] :
    (isolatedParityCount (input := input) (output := output) reference lambda).fst =
      ∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : F) :=
  ParityDualCounts.count_fst _ _

/-- The linear coefficient is the actual odd-winding count. -/
theorem isolatedParityCount_snd [Fintype (IsolatedStrip input output)] :
    (isolatedParityCount (input := input) (output := output) reference lambda).snd =
      ∑ q : IsolatedStrip input output,
        if moduliOddMark reference q.val then (nativeModuliWeight lambda q.val : F) else 0 :=
  ParityDualCounts.count_snd _ _

/-- Both projections keep their meaning on any actual finite energy window. -/
theorem filteredParityCount_eq (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)] :
    filteredParityCount (input := input) (output := output) reference lambda B =
      (⟨∑ q : FilteredIsolatedStrip B input output,
          (nativeModuliWeight lambda q.val.val : F),
        ∑ q : FilteredIsolatedStrip B input output,
          if moduliOddMark reference q.val.val then
            (nativeModuliWeight lambda q.val.val : F) else 0⟩ : DualNumber F) :=
  ParityDualCounts.count_eq _ _

end JainFirst.Pairwise.NativeBoundaryWinding

namespace JainFirst.Pairwise.TrineAmbient

open Floer BoundaryWindingParity

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Direct dual-number count on the actual prescribed isolated fibre. -/
def prescribedParityCount (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian ε p) (other : Bool)
    (reference : ∀ b, Path (0 : AddCircle (2 * Real.pi)) (semicirclePoint (2 * Real.pi) b))
    {F : Type} [Field F] (lambda : Fin 3 → Fˣ) (C : ℝ)
    [Fintype (TrineLowEnergyIsolated D ε hH C other)] : DualNumber F :=
  ParityDualCounts.count
    (fun q : TrineLowEnergyIsolated D ε hH C other ↦ (trineModuliWeight lambda q.val.val : F))
    (fun q ↦ prescribedModuliOddMark D ε hH other reference q.val.val)

/-- The already computed actual local counts give the direct dual number
`ε * c`, with the nonzero native semicircle coefficient `c`. -/
theorem exists_scaledTrine_parity_count {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p) = globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
    (C : ℝ) (hC : 2 ≤ C)
    (reference : ∀ b, Path (0 : AddCircle (2 * Real.pi)) (semicirclePoint (2 * Real.pi) b)) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀), ∀ other : Bool,
      ∃ e : Bool ≃ TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        letI := Fintype.ofEquiv Bool e
        prescribedParityCount (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other reference lambda C =
            (⟨0, (globalArcWeight lambda other false ε hε.1 : F)⟩ : DualNumber F) := by
  obtain ⟨δ, hδ, hcount⟩ :=
    exists_scaledTrine_lowEnergy_isolated_counts lambda D hH hK hinter hJ C hC reference
  refine ⟨δ, hδ, ?_⟩
  intro ε hε other
  obtain ⟨e, he⟩ := hcount ε hε other
  refine ⟨e, ?_⟩
  let := Fintype.ofEquiv Bool e
  apply TrivSqZeroExt.ext
  · exact (ParityDualCounts.count_fst _ _).trans he.1
  · exact (ParityDualCounts.count_snd _ _).trans he.2

end JainFirst.Pairwise.TrineAmbient
