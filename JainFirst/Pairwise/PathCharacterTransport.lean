module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Tactic

@[expose] public section

/-!
# Actual path-space characters and finite weighted counts

A fundamental-group character and actual endpoint reference paths define
transport on paths. Homotopy invariance, gluing, reversal, reference gauge
and naturality are proved in the actual fundamental groupoid.

The final matrix theorem concerns finite families of actual paths. Geometric
Floer theory must supply those families and the path obtained from a strip;
no analytic compactification or count is assumed to exist by this file.
-/

noncomputable section

namespace JainFirst.Pairwise.PathCharacterTransport

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommGroup G]
variable {base : X}

/-- Evaluate an actual loop homotopy class by the prescribed character. -/
def loopValue (chi : FundamentalGroup X base →* G)
    (gamma : Path.Homotopic.Quotient base base) : G :=
  chi (FundamentalGroup.fromPath gamma)

@[simp] theorem loopValue_refl (chi : FundamentalGroup X base →* G) :
    loopValue chi (Path.Homotopic.Quotient.refl base) = 1 := by
  exact map_one chi

theorem loopValue_trans (chi : FundamentalGroup X base →* G)
    (gamma delta : Path.Homotopic.Quotient base base) :
    loopValue chi (gamma.trans delta) = loopValue chi gamma * loopValue chi delta := by
  change chi (FundamentalGroup.fromPath delta * FundamentalGroup.fromPath gamma) = _
  simp [loopValue, mul_comm]

@[simp] theorem loopValue_symm (chi : FundamentalGroup X base →* G)
    (gamma : Path.Homotopic.Quotient base base) :
    loopValue chi gamma.symm = (loopValue chi gamma)⁻¹ := by
  exact map_inv chi (FundamentalGroup.fromPath gamma)

variable {I : Type*} {point : I → X}

/-- Close an endpoint path with the two actual reference paths. -/
def closeClass (reference : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path.Homotopic.Quotient (point i) (point j)) :
    Path.Homotopic.Quotient base base :=
  ((Path.Homotopic.Quotient.mk (reference i)).trans gamma).trans
    (Path.Homotopic.Quotient.mk (reference j)).symm

theorem closeClass_trans (reference : ∀ i, Path base (point i)) {i j k : I}
    (gamma : Path.Homotopic.Quotient (point i) (point j))
    (delta : Path.Homotopic.Quotient (point j) (point k)) :
    closeClass reference (gamma.trans delta) =
      (closeClass reference gamma).trans (closeClass reference delta) := by
  unfold closeClass
  symm
  calc
    _ = ((Path.Homotopic.Quotient.mk (reference i)).trans gamma).trans
        (((Path.Homotopic.Quotient.mk (reference j)).symm.trans
          (Path.Homotopic.Quotient.mk (reference j))).trans
        (delta.trans (Path.Homotopic.Quotient.mk (reference k)).symm)) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by simp [Path.Homotopic.Quotient.trans_assoc]

@[simp] theorem closeClass_refl (reference : ∀ i, Path base (point i)) (i : I) :
    closeClass reference (Path.Homotopic.Quotient.refl (point i)) =
      Path.Homotopic.Quotient.refl base := by
  simp [closeClass]

/-- The unit weight of an actual path, with fixed reference paths. -/
def pathWeight (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path (point i) (point j)) : G :=
  loopValue chi (closeClass reference (Path.Homotopic.Quotient.mk gamma))

theorem pathWeight_homotopic (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) {i j : I}
    {gamma delta : Path (point i) (point j)} (h : gamma.Homotopic delta) :
    pathWeight chi reference gamma = pathWeight chi reference delta := by
  unfold pathWeight
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem pathWeight_trans (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) {i j k : I}
    (gamma : Path (point i) (point j)) (delta : Path (point j) (point k)) :
    pathWeight chi reference (gamma.trans delta) =
      pathWeight chi reference gamma * pathWeight chi reference delta := by
  simp only [pathWeight, Path.Homotopic.Quotient.mk_trans, closeClass_trans, loopValue_trans]

@[simp] theorem pathWeight_refl (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) (i : I) :
    pathWeight chi reference (Path.refl (point i)) = 1 := by
  simp [pathWeight, Path.Homotopic.Quotient.mk_refl]

@[simp] theorem pathWeight_symm (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path (point i) (point j)) :
    pathWeight chi reference gamma.symm = (pathWeight chi reference gamma)⁻¹ := by
  have h := pathWeight_homotopic chi reference (Path.Homotopic.trans_symm gamma)
  rw [pathWeight_trans, pathWeight_refl] at h
  exact (eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h))

/-- Gauge factor of a literal change of endpoint reference. -/
def referenceGauge (chi : FundamentalGroup X base →* G)
    (old new : ∀ i, Path base (point i)) (i : I) : G :=
  loopValue chi ((Path.Homotopic.Quotient.mk (new i)).trans
    (Path.Homotopic.Quotient.mk (old i)).symm)

private theorem cancel_reference {a b c : X}
    (r : Path.Homotopic.Quotient a b) (gamma : Path.Homotopic.Quotient b c) :
    r.symm.trans (r.trans gamma) = gamma := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem pathWeight_reference_change (chi : FundamentalGroup X base →* G)
    (old new : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path (point i) (point j)) :
    pathWeight chi new gamma = referenceGauge chi old new i *
      pathWeight chi old gamma * (referenceGauge chi old new j)⁻¹ := by
  let a := (Path.Homotopic.Quotient.mk (new i)).trans
    (Path.Homotopic.Quotient.mk (old i)).symm
  let b := (Path.Homotopic.Quotient.mk (new j)).trans
    (Path.Homotopic.Quotient.mk (old j)).symm
  have hb : b.symm = (Path.Homotopic.Quotient.mk (old j)).trans
      (Path.Homotopic.Quotient.mk (new j)).symm := by
    change (Path.Homotopic.Quotient.mk ((new j).trans (old j).symm)).symm = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  have hc : closeClass new (Path.Homotopic.Quotient.mk gamma) =
      (a.trans (closeClass old (Path.Homotopic.Quotient.mk gamma))).trans b.symm := by
    rw [hb]
    simp [a, closeClass, Path.Homotopic.Quotient.trans_assoc, cancel_reference]
  unfold pathWeight
  rw [hc, loopValue_trans, loopValue_trans, loopValue_symm]
  rfl

@[simp] theorem referenceGauge_self (chi : FundamentalGroup X base →* G)
    (reference : ∀ i, Path base (point i)) (i : I) :
    referenceGauge chi reference reference i = 1 := by
  simp [referenceGauge]

/-- Reference changes compose by multiplication of their actual loop values. -/
theorem referenceGauge_trans (chi : FundamentalGroup X base →* G)
    (a b c : ∀ i, Path base (point i)) (i : I) :
    referenceGauge chi a c i = referenceGauge chi a b i * referenceGauge chi b c i := by
  unfold referenceGauge
  rw [mul_comm, ← loopValue_trans]
  congr 1
  simp [Path.Homotopic.Quotient.trans_assoc, cancel_reference]

theorem closeClass_map (f : C(X,Y)) (reference : ∀ i, Path base (point i))
    {i j : I} (gamma : Path (point i) (point j)) :
    closeClass (fun i => (reference i).map f.continuous)
        (Path.Homotopic.Quotient.mk (gamma.map f.continuous)) =
      (closeClass reference (Path.Homotopic.Quotient.mk gamma)).map f := by
  change Path.Homotopic.Quotient.mk
      (((reference i).map f.continuous).trans (gamma.map f.continuous) |>.trans
        ((reference j).map f.continuous).symm) = _
  rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans,
    Path.Homotopic.Quotient.mk_map]
  rfl

/-- Naturality allows the target basepoint to be `f base`; no fixed point
of the geometric symmetry is required. -/
theorem pathWeight_map (f : C(X,Y)) (chi : FundamentalGroup Y (f base) →* G)
    (reference : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path (point i) (point j)) :
    pathWeight chi (fun i => (reference i).map f.continuous) (gamma.map f.continuous) =
      pathWeight (chi.comp (FundamentalGroup.map f base)) reference gamma := by
  unfold pathWeight
  rw [closeClass_map]
  rfl

/-- Inverting the character and reversing the strip parameter cancel.
This is the coefficient part of antipodal strip reversal. -/
theorem pathWeight_map_symm (f : C(X,Y))
    (chiX : FundamentalGroup X base →* G) (chiY : FundamentalGroup Y (f base) →* G)
    (hinv : ∀ gamma, chiY (FundamentalGroup.map f base gamma) = (chiX gamma)⁻¹)
    (reference : ∀ i, Path base (point i)) {i j : I}
    (gamma : Path (point i) (point j)) :
    pathWeight chiY (fun i => (reference i).map f.continuous)
        (gamma.symm.map f.continuous) = pathWeight chiX reference gamma := by
  rw [pathWeight_map, pathWeight_symm]
  change (chiY (FundamentalGroup.map f base
    (FundamentalGroup.fromPath (closeClass reference (Path.Homotopic.Quotient.mk gamma)))))⁻¹ = _
  rw [hinv, inv_inv]
  rfl

section Basepoint

variable {newBase : X}

/-- Transport a loop at a new basepoint along an actual connecting path. -/
def conjugateLoop (bridge : Path base newBase)
    (gamma : Path.Homotopic.Quotient newBase newBase) :
    Path.Homotopic.Quotient base base :=
  ((Path.Homotopic.Quotient.mk bridge).trans gamma).trans
    (Path.Homotopic.Quotient.mk bridge).symm

theorem conjugateLoop_trans (bridge : Path base newBase)
    (gamma delta : Path.Homotopic.Quotient newBase newBase) :
    conjugateLoop bridge (gamma.trans delta) =
      (conjugateLoop bridge gamma).trans (conjugateLoop bridge delta) :=
  closeClass_trans (point := fun _ : Unit => newBase) (fun _ => bridge)
    (i := ()) (j := ()) (k := ()) gamma delta

/-- The actual fundamental-group character at a different basepoint. -/
def rebaseCharacter (chi : FundamentalGroup X base →* G) (bridge : Path base newBase) :
    FundamentalGroup X newBase →* G where
  toFun gamma := loopValue chi (conjugateLoop bridge gamma.toPath)
  map_one' := by
    change loopValue chi (conjugateLoop bridge (Path.Homotopic.Quotient.refl newBase)) = 1
    simp [conjugateLoop]
  map_mul' gamma delta := by
    change loopValue chi (conjugateLoop bridge (delta.toPath.trans gamma.toPath)) = _
    rw [conjugateLoop_trans, loopValue_trans, mul_comm]

/-- Rebase the character and prepend the bridge to endpoint references.
The resulting weight is literally unchanged. -/
theorem pathWeight_rebase (chi : FundamentalGroup X base →* G)
    (bridge : Path base newBase) (reference : ∀ i, Path newBase (point i))
    {i j : I} (gamma : Path (point i) (point j)) :
    pathWeight (rebaseCharacter chi bridge) reference gamma =
      pathWeight chi (fun i => bridge.trans (reference i)) gamma := by
  change loopValue chi (conjugateLoop bridge
      (closeClass reference (Path.Homotopic.Quotient.mk gamma))) = _
  have hr : (Path.Homotopic.Quotient.mk (bridge.trans (reference j))).symm =
      (Path.Homotopic.Quotient.mk (reference j)).symm.trans
        (Path.Homotopic.Quotient.mk bridge).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  change loopValue chi _ = loopValue chi _
  congr 1
  unfold conjugateLoop closeClass
  rw [hr, Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The abelian character at a new basepoint is independent of the bridge.
No simple-connectivity hypothesis is needed. -/
theorem rebaseCharacter_independent (chi : FundamentalGroup X base →* G)
    (a b : Path base newBase) : rebaseCharacter chi a = rebaseCharacter chi b := by
  apply MonoidHom.ext
  intro gamma
  obtain ⟨p, hp⟩ := Quotient.exists_rep gamma.toPath
  have h := pathWeight_reference_change chi (point := fun _ : Unit => newBase)
    (fun _ => a) (fun _ => b) (i := ()) (j := ()) p
  have hc : referenceGauge chi (fun _ : Unit => a) (fun _ => b) () *
      pathWeight chi (fun _ : Unit => a) (i := ()) (j := ()) p *
        (referenceGauge chi (fun _ : Unit => a) (fun _ => b) ())⁻¹ =
      pathWeight chi (fun _ : Unit => a) (i := ()) (j := ()) p := by
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  rw [hc] at h
  change loopValue chi (conjugateLoop a gamma.toPath) =
    loopValue chi (conjugateLoop b gamma.toPath)
  rw [← hp]
  exact h.symm

/-- Full endpoint gauge formula, including a change of basepoint. -/
theorem pathWeight_change_base_and_references (chi : FundamentalGroup X base →* G)
    (bridge : Path base newBase)
    (old : ∀ i, Path base (point i)) (new : ∀ i, Path newBase (point i))
    {i j : I} (gamma : Path (point i) (point j)) :
    pathWeight (rebaseCharacter chi bridge) new gamma =
      referenceGauge chi old (fun i => bridge.trans (new i)) i *
        pathWeight chi old gamma *
        (referenceGauge chi old (fun i => bridge.trans (new i)) j)⁻¹ := by
  rw [pathWeight_rebase, pathWeight_reference_change chi old]

end Basepoint

section Counts

variable {K : Type*} [CommRing K]
variable (chi : FundamentalGroup X base →* Kˣ)
variable (C : I → I → Type*) [∀ i j, Fintype (C i j)]
variable (path : ∀ i j, C i j → Path (point j) (point i))

/-- The actual weighted finite count, with rows as outputs and columns as inputs. -/
def countMatrix (reference : ∀ i, Path base (point i)) : Matrix I I K :=
  fun i j => ∑ s, ((pathWeight chi reference (path i j s) : Kˣ) : K)

theorem countMatrix_reference_change_entry
    (old new : ∀ i, Path base (point i)) (i j : I) :
    countMatrix chi C path new i j =
      (((referenceGauge chi old new i)⁻¹ : Kˣ) : K) *
        countMatrix chi C path old i j * ((referenceGauge chi old new j : Kˣ) : K) := by
  unfold countMatrix
  simp only [pathWeight_reference_change chi old new, Units.val_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Arbitrary endpoint-reference changes give the exact diagonal conjugation
of finite count matrices. -/
theorem countMatrix_reference_change [Fintype I] [DecidableEq I]
    (old new : ∀ i, Path base (point i)) :
    countMatrix chi C path new =
      Matrix.diagonal (fun i => (((referenceGauge chi old new i)⁻¹ : Kˣ) : K)) *
        countMatrix chi C path old *
        Matrix.diagonal (fun i => ((referenceGauge chi old new i : Kˣ) : K)) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact countMatrix_reference_change_entry chi C path old new i j

end Counts

end JainFirst.Pairwise.PathCharacterTransport
