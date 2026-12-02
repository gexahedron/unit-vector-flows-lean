module

public import JainFirst.Pairwise.TrineLowEnergyMarks
public import JainFirst.Pairwise.WindingDeformation
public import JainFirst.Unconditional.PSS.NaryFilteredCounts

/-! Integer winding of the actual upper boundary of an arbitrary native
trine strip, with reference paths indexed by its actual Hamiltonian chords.
It descends under translation and defines ordinary Laurent-valued native
weights. Their first-order specialization is the actual winding-parity sum.
Boundary concatenation is treated at the level of actual path homotopies;
no analytic gluing or compactification theorem is asserted here. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold LaurentPolynomial

namespace JainFirst.Pairwise.NativeBoundaryWinding

open Floer Floer.SplitProduct NativeTorusWeights TrineAmbient BoundaryWindingParity

set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable (D : StripData trineProductForm)

/-- The point where an actual chord meets the upper native torus. -/
def chordUpperPoint
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) : nativeLabels true :=
  ⟨x.val 1, x.property.2.1⟩

/-- Its actual first angle in the additive circle. -/
def chordUpperAngle
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    AddCircle (2 * Real.pi) :=
  nativeFirstAngle (chordUpperPoint D x)

/-- Closing paths can be chosen for every actual chord by path-connectedness
of the angle circle. Any such choice is allowed in the constructions below. -/
def chordAngleReference
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x) :=
  PathConnectedSpace.somePath _ _

variable {D}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The literal compactified upper boundary, directed from output to input. -/
def stripUpperPath (u : Strip D input output) :
    Path (chordUpperPoint D output) (chordUpperPoint D input) where
  toFun s := ⟨u.map (s,1), u.atUpper s⟩
  continuous_toFun :=
    (u.map.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (u.atOutput 1)
  target' := Subtype.ext (u.atInput 1)

/-- The first angle of the actual upper boundary, with the actual chord ends. -/
def stripAnglePath (u : Strip D input output) :
    Path (chordUpperAngle D output) (chordUpperAngle D input) :=
  (stripUpperPath u).map nativeFirstAngle.continuous

/-- Translating an actual strip changes its upper boundary only by an
endpoint-preserving reparametrization, hence by a path homotopy. -/
theorem stripUpperPath_homotopic_of_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t) = v.map (stripParameter (s+a),t)) :
    (stripUpperPath u).Homotopic (stripUpperPath v) := by
  have hm : u.map = compactStripShift a v.map := by
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    exact ha s t
  let r := JainFirst.Native.BlockG2.lengthShift a
  have hr : Continuous r := JainFirst.Native.BlockG2.continuous_lengthShift.comp
    (continuous_const.prodMk continuous_id)
  have h₀ : r 0 = 0 := JainFirst.Native.BlockG2.lengthShift_start a
  have h₁ : r 1 = 1 := JainFirst.Native.BlockG2.lengthShift_finish a
  have he : stripUpperPath u = (stripUpperPath v).reparam r hr h₀ h₁ := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change u.map (t,1) = v.map (JainFirst.Native.BlockG2.lengthShift a t,1)
    simpa only [compactStripShift_apply] using
      congrArg (fun m : C(ChordInterval × ChordInterval,TrineProduct) ↦ m (t,1)) hm
  rw [he]
  exact ⟨(Path.Homotopy.reparam (stripUpperPath v) r hr h₀ h₁).symm⟩

/-- The actual first-angle path has the same translation invariance. -/
theorem stripAnglePath_homotopic_of_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t) = v.map (stripParameter (s+a),t)) :
    (stripAnglePath u).Homotopic (stripAnglePath v) :=
  (stripUpperPath_homotopic_of_translation u v a ha).map nativeFirstAngle

variable (reference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
  Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))

/-- Integer winding of the actual upper boundary closed by chord references. -/
def stripWinding (u : Strip D input output) : ℤ :=
  boundaryWinding reference (stripAnglePath u)

/-- Actual upper-boundary homotopies preserve integer winding. -/
theorem stripWinding_homotopic (u v : Strip D input output)
    (h : (stripAnglePath u).Homotopic (stripAnglePath v)) :
    stripWinding reference u = stripWinding reference v :=
  boundaryWinding_homotopic reference h

/-- Literal strip translations preserve integer winding. -/
theorem stripWinding_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t) = v.map (stripParameter (s+a),t)) :
    stripWinding reference u = stripWinding reference v :=
  stripWinding_homotopic reference u v
    (stripAnglePath_homotopic_of_translation u v a ha)

/-- Integer winding on the unchanged native translation quotient. -/
def moduliWinding (q : StripModuli input output) : ℤ :=
  Quotient.lift (fun u ↦ stripWinding reference u.val)
    (fun u v h ↦ by
      obtain ⟨a, ha⟩ := h
      exact stripWinding_translation reference u.val v.val a ha) q

@[simp] theorem moduliWinding_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    moduliWinding reference (Quotient.mk (stripTranslation input output) u) =
      stripWinding reference u.val := rfl

/-- Boolean parity of that integer, on the actual native quotient. -/
def moduliOddMark (q : StripModuli input output) : Bool :=
  decide ((moduliWinding reference q : ZMod 2) = 1)

/-- A stationary chord has constant upper boundary and winding zero. -/
@[simp] theorem stripWinding_stationary
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    stripWinding reference (chordStationaryStrip D x) = 0 := by
  have hp : stripAnglePath (chordStationaryStrip D x) = Path.refl (chordUpperAngle D x) := by
    ext s
    rfl
  rw [stripWinding, hp, boundaryWinding_refl]

/-- Winding is additive whenever the actual glued upper boundary is
homotopic to the concatenation of the two actual constituent boundaries. -/
theorem stripWinding_add_of_boundary_homotopy
    {x y z : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D x y) (v : Strip D y z) (w : Strip D x z)
    (h : (stripAnglePath w).Homotopic ((stripAnglePath v).trans (stripAnglePath u))) :
    stripWinding reference w = stripWinding reference v + stripWinding reference u := by
  exact (boundaryWinding_homotopic reference h).trans
    (boundaryWinding_trans reference (stripAnglePath v) (stripAnglePath u))

/-- Reference changes add only the two actual endpoint corrections. -/
theorem stripWinding_reference_change
    (newReference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (u : Strip D input output) :
    stripWinding newReference u = referenceChange reference newReference output +
      stripWinding reference u - referenceChange reference newReference input :=
  boundaryWinding_reference_change reference newReference (stripAnglePath u)

/-- The endpoint correction also holds directly on native strip orbits. -/
theorem moduliWinding_reference_change
    (newReference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (q : StripModuli input output) :
    moduliWinding newReference q = referenceChange reference newReference output +
      moduliWinding reference q - referenceChange reference newReference input := by
  induction q using Quotient.inductionOn with
  | h u => exact stripWinding_reference_change reference newReference u.val

variable {F : Type} [Field F] (lambda : Fin 3 → Fˣ)

/-- Ordinary Laurent weight obtained by multiplying the constructed native
coefficient by the monodromy of the actual upper-boundary winding. -/
def stripLaurentWeight (u : Strip D input output) : F[T;T⁻¹] :=
  LaurentPolynomial.C (nativeStripWeight lambda u : F) *
    LaurentPolynomial.T (stripWinding reference u)

/-- The same ordinary Laurent weight on the actual native quotient. -/
def moduliLaurentWeight (q : StripModuli input output) : F[T;T⁻¹] :=
  LaurentPolynomial.C (nativeModuliWeight lambda q : F) *
    LaurentPolynomial.T (moduliWinding reference q)

@[simp] theorem moduliLaurentWeight_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    moduliLaurentWeight reference lambda (Quotient.mk (stripTranslation input output) u) =
      stripLaurentWeight reference lambda u.val := rfl

/-- The Laurent weight multiplies under actual boundary concatenation and
the corresponding addition of the actual labelled strip classes. -/
theorem stripLaurentWeight_mul_of_boundary_homotopy
    {x y z : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D x y) (v : Strip D y z) (w : Strip D x z)
    (hpath : (stripAnglePath w).Homotopic ((stripAnglePath v).trans (stripAnglePath u)))
    (hclass : w.polygonClass = v.polygonClass + u.polygonClass) :
    stripLaurentWeight reference lambda w =
      stripLaurentWeight reference lambda v * stripLaurentWeight reference lambda u := by
  unfold stripLaurentWeight
  rw [stripWinding_add_of_boundary_homotopy reference u v w hpath,
    LaurentPolynomial.T_add]
  have hc : nativeStripWeight lambda w = nativeStripWeight lambda v * nativeStripWeight lambda u := by
    unfold nativeStripWeight
    rw [hclass, nativePolygonWeight_add]
  rw [hc, Units.val_mul, map_mul]
  ring

/-- Changing chord references acts by the two endpoint Laurent monomials. -/
theorem moduliLaurentWeight_reference_change
    (newReference : ∀ x : HamiltonianChord D (nativeLabels false) (nativeLabels true),
      Path (0 : AddCircle (2 * Real.pi)) (chordUpperAngle D x))
    (q : StripModuli input output) :
    moduliLaurentWeight newReference lambda q =
      LaurentPolynomial.T (referenceChange reference newReference output) *
        moduliLaurentWeight reference lambda q *
          LaurentPolynomial.T (-referenceChange reference newReference input) := by
  unfold moduliLaurentWeight
  rw [moduliWinding_reference_change reference newReference,
    LaurentPolynomial.T_sub, LaurentPolynomial.T_add]
  ring

/-- The ordinary Laurent-valued count over a finite actual isolated fibre. -/
def isolatedLaurentCount [Fintype (IsolatedStrip input output)] : F[T;T⁻¹] :=
  WindingDeformation.windingCount
    (fun q : IsolatedStrip input output ↦ (nativeModuliWeight lambda q.val : F))
    (fun q ↦ moduliWinding reference q.val)

/-- The ordinary Laurent-valued count over a finite actual isolated energy window. -/
def filteredLaurentCount (B : ℝ) [Fintype (FilteredIsolatedStrip B input output)] : F[T;T⁻¹] :=
  WindingDeformation.windingCount
    (fun q : FilteredIsolatedStrip B input output ↦ (nativeModuliWeight lambda q.val.val : F))
    (fun q ↦ moduliWinding reference q.val.val)

/-- This count is the sum of the actual quotient-descended Laurent weights. -/
theorem isolatedLaurentCount_eq_sum [Fintype (IsolatedStrip input output)] :
    isolatedLaurentCount (input := input) (output := output) reference lambda =
      ∑ q : IsolatedStrip input output, moduliLaurentWeight reference lambda q.val := rfl

/-- The filtered count also uses exactly the actual quotient weights. -/
theorem filteredLaurentCount_eq_sum (B : ℝ) [Fintype (FilteredIsolatedStrip B input output)] :
    filteredLaurentCount (input := input) (output := output) reference lambda B =
      ∑ q : FilteredIsolatedStrip B input output,
        moduliLaurentWeight reference lambda q.val.val := rfl

/-- The constant specialization is the complete actual unmarked coefficient sum. -/
theorem firstJet_isolatedLaurentCount_fst [Fintype (IsolatedStrip input output)] :
    (WindingDeformation.firstJet (isolatedLaurentCount (input := input) (output := output) reference lambda)).fst =
      ∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : F) :=
  WindingDeformation.firstJet_windingCount_fst _ _

/-- The linear specialization is the actual odd-winding coefficient sum. -/
theorem firstJet_isolatedLaurentCount_odd [CharP F 2]
    [Fintype (IsolatedStrip input output)] :
    (WindingDeformation.firstJet (isolatedLaurentCount (input := input) (output := output) reference lambda)).snd =
      ∑ q : IsolatedStrip input output,
        if moduliOddMark reference q.val then (nativeModuliWeight lambda q.val : F) else 0 :=
  WindingDeformation.firstJet_windingCount_odd _ _

/-- The constant specialization remains the full unmarked sum within any energy window. -/
theorem firstJet_filteredLaurentCount_fst (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)] :
    (WindingDeformation.firstJet (filteredLaurentCount (input := input) (output := output) reference lambda B)).fst =
      ∑ q : FilteredIsolatedStrip B input output,
        (nativeModuliWeight lambda q.val.val : F) :=
  WindingDeformation.firstJet_windingCount_fst _ _

/-- Within the actual energy window, the linear specialization is exactly
the sum selected by parity of the actual native boundary winding. -/
theorem firstJet_filteredLaurentCount_odd [CharP F 2] (B : ℝ)
    [Fintype (FilteredIsolatedStrip B input output)] :
    (WindingDeformation.firstJet (filteredLaurentCount (input := input) (output := output) reference lambda B)).snd =
      ∑ q : FilteredIsolatedStrip B input output,
        if moduliOddMark reference q.val.val then
          (nativeModuliWeight lambda q.val.val : F) else 0 :=
  WindingDeformation.firstJet_windingCount_odd _ _

end JainFirst.Pairwise.NativeBoundaryWinding
