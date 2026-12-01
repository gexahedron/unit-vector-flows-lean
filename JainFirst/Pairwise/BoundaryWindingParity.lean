module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic

@[expose] public section

/-!
# Actual boundary-path winding marks

The mark is constructed from paths in `AddCircle p`, not postulated as a
gluing-additive label.  Closing an open path with endpoint reference paths
gives an integer winding number; reduction modulo two is the strip mark.
The file proves homotopy invariance, concatenation, reversal, changes of
reference paths, and the opposite marks of the two literal semicircles.

Only ordinary topology and finite algebra are used.  A geometric Floer
compactification still has to supply its actual boundary paths and their
homotopies; this file does not assert such an analytic compactification.
-/

noncomputable section

namespace JainFirst.Pairwise.BoundaryWindingParity

variable {p : ℝ} [Fact (0 < p)]

/-- The native integer winding number, on a homotopy class of actual loops. -/
def winding {x : AddCircle p} (γ : Path.Homotopic.Quotient x x) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath γ)

@[simp] theorem winding_refl (x : AddCircle p) : winding (Path.Homotopic.Quotient.refl x) = 0 := by
  change ((AddCircle.windingNumberIso x) 1).toAdd = 0
  simp

theorem winding_trans {x : AddCircle p} (γ δ : Path.Homotopic.Quotient x x) :
    winding (γ.trans δ) = winding γ + winding δ := by
  change ((AddCircle.windingNumberIso x)
    (FundamentalGroup.fromPath δ * FundamentalGroup.fromPath γ)).toAdd = _
  simp [winding, AddCircle.windingNumber, add_comm]

@[simp] theorem winding_symm {x : AddCircle p} (γ : Path.Homotopic.Quotient x x) :
    winding γ.symm = -winding γ := by
  change ((AddCircle.windingNumberIso x)
    (FundamentalGroup.fromPath γ)⁻¹).toAdd = _
  simp [winding, AddCircle.windingNumber]

variable {ι : Type*} {base : AddCircle p} {point : ι → AddCircle p}

/-- Closing an open boundary class by the two actual reference paths. -/
def closedClass (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path.Homotopic.Quotient (point i) (point j)) : Path.Homotopic.Quotient base base :=
  ((Path.Homotopic.Quotient.mk (reference i)).trans γ).trans (Path.Homotopic.Quotient.mk (reference j)).symm

omit [Fact (0 < p)] in
/-- Intermediate endpoint references cancel in the actual fundamental groupoid. -/
theorem closedClass_trans (reference : ∀ i, Path base (point i)) {i j k : ι}
    (γ : Path.Homotopic.Quotient (point i) (point j)) (δ : Path.Homotopic.Quotient (point j) (point k)) :
    closedClass reference (γ.trans δ) =
      (closedClass reference γ).trans (closedClass reference δ) := by
  unfold closedClass
  symm
  calc
    _ = ((Path.Homotopic.Quotient.mk (reference i)).trans γ).trans
          (((Path.Homotopic.Quotient.mk (reference j)).symm.trans (Path.Homotopic.Quotient.mk (reference j))).trans
            (δ.trans (Path.Homotopic.Quotient.mk (reference k)).symm)) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by simp [Path.Homotopic.Quotient.trans_assoc]

omit [Fact (0 < p)] in
@[simp] theorem closedClass_refl (reference : ∀ i, Path base (point i)) (i : ι) :
    closedClass reference (Path.Homotopic.Quotient.refl (point i)) = Path.Homotopic.Quotient.refl base := by
  simp [closedClass]

/-- Integer winding of an open boundary with fixed endpoint references. -/
def boundaryWinding (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path (point i) (point j)) : ℤ :=
  winding (closedClass reference (Path.Homotopic.Quotient.mk γ))

theorem boundaryWinding_homotopic (reference : ∀ i, Path base (point i)) {i j : ι}
    {γ δ : Path (point i) (point j)} (h : γ.Homotopic δ) :
    boundaryWinding reference γ = boundaryWinding reference δ := by
  unfold boundaryWinding
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem boundaryWinding_trans (reference : ∀ i, Path base (point i)) {i j k : ι}
    (γ : Path (point i) (point j)) (δ : Path (point j) (point k)) :
    boundaryWinding reference (γ.trans δ) =
      boundaryWinding reference γ + boundaryWinding reference δ := by
  simp only [boundaryWinding, Path.Homotopic.Quotient.mk_trans, closedClass_trans, winding_trans]

@[simp] theorem boundaryWinding_refl (reference : ∀ i, Path base (point i)) (i : ι) :
    boundaryWinding reference (Path.refl (point i)) = 0 := by
  simp [boundaryWinding, Path.Homotopic.Quotient.mk_refl]

theorem boundaryWinding_symm (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path (point i) (point j)) :
    boundaryWinding reference γ.symm = -boundaryWinding reference γ := by
  have h := boundaryWinding_homotopic reference (Path.Homotopic.trans_symm γ)
  rw [boundaryWinding_trans, boundaryWinding_refl] at h
  omega

/-- The actual winding mark with values in `ZMod 2`. -/
def mark (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path (point i) (point j)) : ZMod 2 :=
  boundaryWinding reference γ

theorem mark_homotopic (reference : ∀ i, Path base (point i)) {i j : ι}
    {γ δ : Path (point i) (point j)} (h : γ.Homotopic δ) :
    mark reference γ = mark reference δ := by
  exact congrArg (fun n : ℤ => (n : ZMod 2)) (boundaryWinding_homotopic reference h)

theorem mark_trans (reference : ∀ i, Path base (point i)) {i j k : ι}
    (γ : Path (point i) (point j)) (δ : Path (point j) (point k)) :
    mark reference (γ.trans δ) = mark reference γ + mark reference δ := by
  simp [mark, boundaryWinding_trans]

@[simp] theorem mark_refl (reference : ∀ i, Path base (point i)) (i : ι) :
    mark reference (Path.refl (point i)) = 0 := by
  simp [mark]

@[simp] theorem mark_symm (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path (point i) (point j)) : mark reference γ.symm = mark reference γ := by
  simp [mark, boundaryWinding_symm, CharTwo.neg_eq]

/-- Boolean form accepted by the finite-count parity infrastructure. -/
def oddMark (reference : ∀ i, Path base (point i)) {i j : ι}
    (γ : Path (point i) (point j)) : Bool :=
  decide (mark reference γ = 1)

theorem oddMark_trans (reference : ∀ i, Path base (point i)) {i j k : ι}
    (γ : Path (point i) (point j)) (δ : Path (point j) (point k)) :
    oddMark reference (γ.trans δ) = Bool.xor (oddMark reference γ) (oddMark reference δ) := by
  have h : ∀ a b : ZMod 2,
      decide (a + b = 1) = Bool.xor (decide (a = 1)) (decide (b = 1)) := by decide
  simp only [oddMark, mark_trans]
  exact h _ _

theorem oddMark_homotopic (reference : ∀ i, Path base (point i)) {i j : ι}
    {γ δ : Path (point i) (point j)} (h : γ.Homotopic δ) :
    oddMark reference γ = oddMark reference δ := by
  simp only [oddMark, mark_homotopic reference h]

/-- Changing a reference path is measured by an actual based loop. -/
def referenceChange (old new : ∀ i, Path base (point i)) (i : ι) : ℤ :=
  winding ((Path.Homotopic.Quotient.mk (new i)).trans
    (Path.Homotopic.Quotient.mk (old i)).symm)

omit [Fact (0 < p)] in
private theorem cancel_reference {a b c : AddCircle p}
    (r : Path.Homotopic.Quotient a b) (γ : Path.Homotopic.Quotient b c) :
    r.symm.trans (r.trans γ) = γ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem boundaryWinding_reference_change (old new : ∀ i, Path base (point i))
    {i j : ι} (γ : Path (point i) (point j)) :
    boundaryWinding new γ =
      referenceChange old new i + boundaryWinding old γ - referenceChange old new j := by
  let a := (Path.Homotopic.Quotient.mk (new i)).trans
    (Path.Homotopic.Quotient.mk (old i)).symm
  let b := (Path.Homotopic.Quotient.mk (new j)).trans
    (Path.Homotopic.Quotient.mk (old j)).symm
  have hb : b.symm = (Path.Homotopic.Quotient.mk (old j)).trans
      (Path.Homotopic.Quotient.mk (new j)).symm := by
    change (Path.Homotopic.Quotient.mk
      ((new j).trans (old j).symm)).symm = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  have hc : closedClass new (Path.Homotopic.Quotient.mk γ) =
      (a.trans (closedClass old (Path.Homotopic.Quotient.mk γ))).trans b.symm := by
    rw [hb]
    simp [a, closedClass, Path.Homotopic.Quotient.trans_assoc, cancel_reference]
  unfold boundaryWinding
  rw [hc, winding_trans, winding_trans, winding_symm]
  rfl

theorem mark_reference_change (old new : ∀ i, Path base (point i))
    {i j : ι} (γ : Path (point i) (point j)) :
    mark new γ = (referenceChange old new i : ZMod 2) + mark old γ +
      (referenceChange old new j : ZMod 2) := by
  unfold mark
  rw [boundaryWinding_reference_change old new]
  simp [sub_eq_add_neg, CharTwo.neg_eq]

/-- Both boundary paths acquire the same endpoint correction. -/
theorem mark_difference_reference_independent (old new : ∀ i, Path base (point i))
    {i j : ι} (γ δ : Path (point i) (point j)) :
    mark new γ + mark new δ = mark old γ + mark old δ := by
  rw [mark_reference_change old new γ, mark_reference_change old new δ]
  have h (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x
  linear_combination h (referenceChange old new i : ZMod 2) +
    h (referenceChange old new j : ZMod 2)

/-- Positive semicircle, written as an actual path in the quotient circle. -/
def positiveSemicircle (p : ℝ) : Path (0 : AddCircle p) ((p / 2 : ℝ) : AddCircle p) where
  toFun t := ((p * (t : ℝ) / 2 : ℝ) : AddCircle p)
  source' := by simp
  target' := by simp
  continuous_toFun := by fun_prop

/-- Negative semicircle, with the same two endpoints in the quotient circle. -/
def negativeSemicircle (p : ℝ) : Path (0 : AddCircle p) ((p / 2 : ℝ) : AddCircle p) where
  toFun t := ((-p * (t : ℝ) / 2 : ℝ) : AddCircle p)
  source' := by simp
  target' := by
    change ((-p * 1 / 2 : ℝ) : AddCircle p) = _
    rw [mul_one]
    rw [show -p / 2 = p / 2 - p by ring, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  continuous_toFun := by fun_prop

/-- The two local arcs, traversed with opposite orientation, are literally one turn. -/
theorem semicircle_difference (p : ℝ) :
    (positiveSemicircle p).trans (negativeSemicircle p).symm =
      AddCircle.zsmulLoop p 0 1 := by
  ext t
  rw [Path.trans_apply]
  split_ifs with h
  · change ((p * (2 * (t : ℝ)) / 2 : ℝ) : AddCircle p) =
      (((1 : ℤ) • ((t : ℝ) * p) + 0 : ℝ) : AddCircle p)
    simp only [one_zsmul, add_zero]
    congr 1
    ring
  · change ((-p * (1 - (2 * (t : ℝ) - 1)) / 2 : ℝ) : AddCircle p) =
      (((1 : ℤ) • ((t : ℝ) * p) + 0 : ℝ) : AddCircle p)
    simp only [one_zsmul, add_zero]
    have he : -p * (1 - (2 * (t : ℝ) - 1)) / 2 = (t : ℝ) * p - p := by ring
    rw [he, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

/-- The two circle endpoints of the local maximum and minimum. -/
abbrev semicirclePoint (p : ℝ) (b : Bool) : AddCircle p :=
  if b then ((p / 2 : ℝ) : AddCircle p) else 0

/-- One explicit choice of endpoint references, used only to compute a value. -/
def semicircleReference (p : ℝ) : ∀ b, Path (0 : AddCircle p) (semicirclePoint p b)
  | false => Path.refl 0
  | true => positiveSemicircle p

theorem boundaryWinding_positiveSemicircle :
    boundaryWinding (i := false) (j := true) (semicircleReference p)
      (positiveSemicircle p) = 0 := by
  simp [boundaryWinding, closedClass, semicircleReference,
    Path.Homotopic.Quotient.mk_refl]

theorem boundaryWinding_oneTurn :
    boundaryWinding (i := false) (j := false) (semicircleReference p)
      (AddCircle.zsmulLoop p 0 1) = 1 := by
  have hr : (Path.Homotopic.Quotient.refl (0 : AddCircle p)).symm =
      Path.Homotopic.Quotient.refl 0 := rfl
  change winding (((Path.Homotopic.Quotient.refl (0 : AddCircle p)).trans
    (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop p 0 1))).trans
      (Path.Homotopic.Quotient.refl 0).symm) = 1
  rw [hr, Path.Homotopic.Quotient.refl_trans]
  erw [Path.Homotopic.Quotient.trans_refl]
  exact AddCircle.windingNumber_zsmulLoop (p := p) 0 1

theorem boundaryWinding_negativeSemicircle :
    boundaryWinding (i := false) (j := true) (semicircleReference p)
      (negativeSemicircle p) = -1 := by
  have h := boundaryWinding_trans (i := false) (j := true) (k := false)
    (semicircleReference p) (positiveSemicircle p) (negativeSemicircle p).symm
  rw [semicircle_difference, boundaryWinding_oneTurn, boundaryWinding_positiveSemicircle,
    boundaryWinding_symm] at h
  omega

/-- The two literal local arcs have opposite marks for every reference choice. -/
theorem semicircle_marks_sum_one
    (reference : ∀ b, Path (0 : AddCircle p) (semicirclePoint p b)) :
    mark (i := false) (j := true) reference (positiveSemicircle p) +
      mark (i := false) (j := true) reference (negativeSemicircle p) = 1 := by
  rw [mark_difference_reference_independent (semicircleReference p) reference]
  simp [mark, boundaryWinding_positiveSemicircle, boundaryWinding_negativeSemicircle]

theorem semicircle_oddMarks_opposite
    (reference : ∀ b, Path (0 : AddCircle p) (semicirclePoint p b)) :
    oddMark (i := false) (j := true) reference (positiveSemicircle p) =
      !(oddMark (i := false) (j := true) reference (negativeSemicircle p)) := by
  have h : ∀ a b : ZMod 2, a + b = 1 →
      decide (a = 1) = !(decide (b = 1)) := by decide
  exact h _ _ (semicircle_marks_sum_one reference)

omit [Fact (0 < p)] in
/-- Equality of lifted endpoints already supplies the required homotopy;
no choice of parametrization of a gradient arc is relevant. -/
theorem projected_paths_homotopic {a b : ℝ} (γ δ : Path a b) :
    (γ.map (AddCircle.continuous_mk' p)).Homotopic
      (δ.map (AddCircle.continuous_mk' p)) :=
  (SimplyConnectedSpace.paths_homotopic γ δ).map
    ⟨fun x : ℝ => (x : AddCircle p), AddCircle.continuous_mk' p⟩

/-- The local two-arc coefficient, with the mark actually constructed above. -/
theorem odd_semicircle_pair_sum {R : Type*} [AddZeroClass R]
    (reference : ∀ b, Path (0 : AddCircle p) (semicirclePoint p b)) (a : R) :
    (if oddMark (i := false) (j := true) reference (positiveSemicircle p) then a else 0) +
      (if oddMark (i := false) (j := true) reference (negativeSemicircle p) then a else 0) = a := by
  rw [semicircle_oddMarks_opposite]
  cases oddMark (i := false) (j := true) reference (negativeSemicircle p) <;> simp

section Projection

variable {X : Type*} [TopologicalSpace X] {xbase : X} {xpoint : ι → X}

/-- A circle coordinate of an actual boundary path in any space, including a torus. -/
def projectedOddMark (coordinate : C(X, AddCircle p))
    (reference : ∀ i, Path xbase (xpoint i)) {i j : ι} (γ : Path (xpoint i) (xpoint j)) : Bool :=
  oddMark (fun k => (reference k).map coordinate.continuous) (γ.map coordinate.continuous)

theorem projectedOddMark_homotopic (coordinate : C(X, AddCircle p))
    (reference : ∀ i, Path xbase (xpoint i)) {i j : ι}
    {γ δ : Path (xpoint i) (xpoint j)} (h : γ.Homotopic δ) :
    projectedOddMark coordinate reference γ = projectedOddMark coordinate reference δ :=
  oddMark_homotopic _ (h.map coordinate)

theorem projectedOddMark_trans (coordinate : C(X, AddCircle p))
    (reference : ∀ i, Path xbase (xpoint i)) {i j k : ι}
    (γ : Path (xpoint i) (xpoint j)) (δ : Path (xpoint j) (xpoint k)) :
    projectedOddMark coordinate reference (γ.trans δ) =
      Bool.xor (projectedOddMark coordinate reference γ) (projectedOddMark coordinate reference δ) := by
  unfold projectedOddMark
  rw [Path.map_trans, oddMark_trans]

end Projection

section Torus

variable {X J : Type*} [TopologicalSpace X] {xbase : X} {xpoint : ι → X}

/-- The actual angle coordinate supplied by a torus parametrization.
The graph repository already constructs such a homeomorphism for its Clifford torus. -/
def torusCoordinate (e : X ≃ₜ (J → Circle)) (j : J) : C(X, AddCircle (2 * Real.pi)) where
  toFun x := AddCircle.homeomorphCircle'.symm (e x j)
  continuous_toFun := by fun_prop

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def torusOddMark (e : X ≃ₜ (J → Circle)) (j : J)
    (reference : ∀ i, Path xbase (xpoint i)) {a b : ι} (γ : Path (xpoint a) (xpoint b)) : Bool :=
  projectedOddMark (torusCoordinate e j) reference γ

theorem torusOddMark_trans (e : X ≃ₜ (J → Circle)) (j : J)
    (reference : ∀ i, Path xbase (xpoint i)) {a b c : ι}
    (γ : Path (xpoint a) (xpoint b)) (δ : Path (xpoint b) (xpoint c)) :
    torusOddMark e j reference (γ.trans δ) =
      Bool.xor (torusOddMark e j reference γ) (torusOddMark e j reference δ) :=
  projectedOddMark_trans _ _ _ _

theorem torusOddMark_homotopic (e : X ≃ₜ (J → Circle)) (j : J)
    (reference : ∀ i, Path xbase (xpoint i)) {a b : ι}
    {γ δ : Path (xpoint a) (xpoint b)} (h : γ.Homotopic δ) :
    torusOddMark e j reference γ = torusOddMark e j reference δ :=
  projectedOddMark_homotopic _ _ h

end Torus

end JainFirst.Pairwise.BoundaryWindingParity
