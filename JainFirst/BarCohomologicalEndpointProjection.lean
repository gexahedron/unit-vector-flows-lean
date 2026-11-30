module

public import JainFirst.BarCohomologicalObstruction
public import JainFirst.BarCohomologicalRealization
import all JainFirst.BarCohomologicalObstruction
import all JainFirst.BarCohomologyRealization
import all JainFirst.ParityBarFactorization
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedTransportCategory

/-!
# Closed endpoint projections and the remaining composition obstruction

The Hom contraction projects any homogeneous cochain onto a cycle of the same parity.
Applied in the actual twisted category, it gives closed even endpoint maps without
constructing units on that category. For closed endpoint maps the difference between
composition and bar evaluation is itself closed. It is a boundary exactly when its
original-Hom cohomology projection vanishes, and the contraction then gives an explicit
boundary witness. No vanishing of that last obstruction is asserted here.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.AInfinityCategory

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

/-- Projection onto cycles, fixing every cycle, using the BF7 Hom contraction. -/
def cochainCycleProjection (X Y : O) : Module.End K (Q.hom X Y) :=
  LinearMap.id - (C.homCohomologyContraction X Y).homotopy ∘ₗ C.m.differential X Y

/-- The Hom projection takes values in actual cycles. -/
theorem cochainCycleProjection_closed (X Y : O) (f : Q.hom X Y) :
    C.m.differential X Y (cochainCycleProjection C X Y f) = 0 := by
  let c := C.homCohomologyContraction X Y
  have hs : C.m.differential X Y (C.m.differential X Y f) = 0 :=
    LinearMap.congr_fun (C.differential_sq X Y) f
  have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM
    (C.m.differential X Y f)
  have hp : c.proj (C.m.differential X Y f) = 0 := by simp
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hs, map_zero, add_zero,
    LinearMap.sub_apply, LinearMap.id_apply, hp, sub_zero] at h
  change C.m.differential X Y (f - c.homotopy (C.m.differential X Y f)) = 0
  rw [map_sub, h, sub_self]

/-- Projection fixes a cochain which is already closed. -/
theorem cochainCycleProjection_eq_self (X Y : O) (f : Q.hom X Y)
    (hf : C.m.differential X Y f = 0) : cochainCycleProjection C X Y f = f := by
  simp only [cochainCycleProjection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hf, map_zero, sub_zero]

/-- Projection onto cycles is idempotent. -/
theorem cochainCycleProjection_idempotent (X Y : O) :
    cochainCycleProjection C X Y ∘ₗ cochainCycleProjection C X Y =
      cochainCycleProjection C X Y := by
  ext f
  exact cochainCycleProjection_eq_self C X Y _ (cochainCycleProjection_closed C X Y f)

/-- Projection onto cycles preserves each homogeneous parity. -/
theorem cochainCycleProjection_mem_grade (X Y : O) {p : ZMod 2} {f : Q.hom X Y}
    (hf : f ∈ (Q.grading X Y).piece p) :
    cochainCycleProjection C X Y f ∈ (Q.grading X Y).piece p := by
  apply Submodule.sub_mem _ hf
  have h := (C.homCohomologyContraction_homotopy_isHomogeneous X Y).map_mem
    (C.differential_mem_grade X Y hf)
  have hp : (p + 1 : ZMod 2) + 1 = p := by
    calc
      _ = p + ((1 : ZMod 2) + 1) := by abel
      _ = p := by rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  rwa [hp] at h

/-- On cycles, vanishing of the Hom contraction projection is exactly being a boundary. -/
theorem cycle_mem_range_iff_projection_eq_zero (X Y : O) (f : Q.hom X Y)
    (hf : C.m.differential X Y f = 0) :
    f ∈ LinearMap.range (C.m.differential X Y) ↔
      (C.homCohomologyContraction X Y).proj f = 0 := by
  let c := C.homCohomologyContraction X Y
  constructor
  · rintro ⟨g, rfl⟩
    exact c.proj_dM_apply g
  · intro hp
    change c.proj f = 0 at hp
    have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM f
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hf, map_zero, add_zero,
      LinearMap.sub_apply, LinearMap.id_apply, hp, sub_zero] at h
    exact ⟨c.homotopy f, h⟩

/-- A normalized contraction has zero homotopy when the original differential is zero. -/
theorem homCohomologyContraction_homotopy_eq_zero (X Y : O)
    (hd : C.m.differential X Y = 0) :
    (C.homCohomologyContraction X Y).homotopy = 0 := by
  let c := C.homCohomologyContraction X Y
  ext f
  have hi : c.incl (c.proj f) = f := by
    have h := c.incl_proj_apply f
    simpa only [hd, LinearMap.zero_apply, sub_zero, map_zero] using h
  change c.homotopy f = 0
  rw [← hi]
  exact LinearMap.congr_fun c.homotopy_comp_incl (c.proj f)

namespace OneSidedTwistedComplex

set_option allowUnsafeReducibility true in
attribute [local reducible] homQuiver ParityLinearQuiver.ofHom
attribute [local irreducible] twistedCategory

/-- A linear projection from even twisted cochains onto closed even twisted cochains. -/
def closedEvenProjection (T S : C.OneSidedTwistedComplex) :
    homPiece T S 0 →ₗ[K] TwoSidedBar.closedEven C T S :=
  (((twistedCategory C).cochainCycleProjection T S).domRestrict (homPiece T S 0)).codRestrict _
    fun f ↦ ⟨(twistedCategory C).cochainCycleProjection_mem_grade T S f.property,
      LinearMap.mem_ker.mpr (by
        rw [← twistedCategory_differential]
        exact (twistedCategory C).cochainCycleProjection_closed T S f.val)⟩

/-- The closed endpoint projection fixes every already closed even cochain. -/
theorem closedEvenProjection_eq_self (T S : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C T S) :
    (closedEvenProjection C T S ⟨f.val, by
      have h := f.property
      change f.val ∈ homPiece T S 0 ∧ homDifferential T S f.val = 0 at h
      exact h.1⟩).val = f.val := by
  apply (twistedCategory C).cochainCycleProjection_eq_self
  rw [twistedCategory_differential]
  have h := f.property
  change f.val ∈ homPiece T S 0 ∧ homDifferential T S f.val = 0 at h
  exact h.2

section SuffixEndpoints

open TwoSidedBar

variable (A X : O) {l N : ℕ} (r : Fin l → Fin l → Q.hom A A)
  (hr : ∀ i j, j ≤ i → r i j = 0) (s : Fin l → ZMod 2)
  (hgrade : ∀ i j, r i j ∈ (Q.grading A A).piece (1 + s j - s i))
  (hproj : ∀ (n : ℕ) (i j : Fin l), j.val = i.val + (n + 1) →
    (C.homCohomologyContraction A A).proj
      (maurerCartan C (fun _ : Fin l ↦ A) (recursiveCurvatureCorrection C A r n) i j) = 0)
  (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N))
  (hb : ∀ i, b i ∈ (suffixGrading X A X N).piece (-s i))

/-- The original finite suffix incoming row projects to an actual closed even endpoint
for the recursively corrected complex. No composition identity is claimed by this definition. -/
def correctedSuffixIncoming (z : cyclesZero C X A X)
    (hz : z.val ∈ lengthFiltration X A X N) :
    closedEven C (single C X 0) (correctedTwistedComplex C A r hr s hgrade hproj) :=
  closedEvenProjection C _ _ ⟨(fun _ j ↦ suffixInput X A X b z.val j), by
    apply (mem_homPiece_iff _ _ _ _).mpr
    intro i j
    change suffixInput X A X b z.val j ∈ (Q.grading X A).piece (0 + s j - 0)
    simpa only [zero_add, sub_zero] using suffixInput_even X A X b s hb z.property.1 hz j⟩

/-- The original finite suffix outgoing column projects to an actual closed even endpoint
for the recursively corrected complex. Its composition comparison remains to be proved. -/
def correctedSuffixOutgoing :
    closedEven C (correctedTwistedComplex C A r hr s hgrade hproj) (single C X 0) :=
  closedEvenProjection C _ _ ⟨(fun i _ ↦ suffixOutput X A X N (b i)), by
    apply (mem_homPiece_iff _ _ _ _).mpr
    intro i j
    change suffixOutput X A X N (b i) ∈ (Q.grading A X).piece (0 + 0 - s i)
    simpa only [add_zero, zero_sub] using suffixOutput_mem_piece X A X b
      (suffixGrading X A X N) s hb (suffixOutput_isHomogeneous X A X N) i⟩

end SuffixEndpoints

/-- Composition through a finite twisted complex is an original cycle for closed endpoints. -/
theorem composeThrough_closed (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C Y 0)) :
    C.m.differential X Y (TwoSidedBar.composeThrough C X Y T f.val g.val) = 0 := by
  let z := singletonCycle C X Y ((twistedCategory C).cyclesComp _ _ _
    (closedCycle C (single C X 0) T f) (closedCycle C T (single C Y 0) g))
  have hz : z.val = TwoSidedBar.composeThrough C X Y T f.val g.val := by
    dsimp only [z, singletonCycle]
    rw [(twistedCategory C).coe_cyclesComp, twisted_comp_single_ends]
    rfl
  rw [← hz]
  exact LinearMap.mem_ker.mp z.property

/-- For closed endpoint maps, the boundary comparison with bar evaluation is exactly
one explicit original-Hom cohomology projection. Its vanishing remains a premise. -/
theorem composeThrough_sub_evaluate_mem_range_iff (A X : O)
    (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C X 0)) (z : TwoSidedBar.cyclesZero C X A X) :
    TwoSidedBar.composeThrough C X X T f.val g.val - TwoSidedBar.evaluate C X A X z.val ∈
        LinearMap.range (C.m.differential X X) ↔
      (C.homCohomologyContraction X X).proj
        (TwoSidedBar.composeThrough C X X T f.val g.val -
          TwoSidedBar.evaluate C X A X z.val) = 0 := by
  apply cycle_mem_range_iff_projection_eq_zero
  rw [map_sub, composeThrough_closed C X X T f g]
  have hz := LinearMap.mem_ker.mp (TwoSidedBar.evaluateCycles C X A X z).property
  change C.m.differential X X (TwoSidedBar.evaluate C X A X z.val) = 0 at hz
  rw [hz, sub_self]

/-- When the explicit composition obstruction vanishes, the original Hom homotopy
is a boundary witness for composition minus evaluation. -/
theorem differential_composition_homotopy (A X : O) (T : C.OneSidedTwistedComplex)
    (f : TwoSidedBar.closedEven C (single C X 0) T)
    (g : TwoSidedBar.closedEven C T (single C X 0)) (z : TwoSidedBar.cyclesZero C X A X)
    (hp : (C.homCohomologyContraction X X).proj
      (TwoSidedBar.composeThrough C X X T f.val g.val -
        TwoSidedBar.evaluate C X A X z.val) = 0) :
    C.m.differential X X ((C.homCohomologyContraction X X).homotopy
      (TwoSidedBar.composeThrough C X X T f.val g.val -
        TwoSidedBar.evaluate C X A X z.val)) =
      TwoSidedBar.composeThrough C X X T f.val g.val -
        TwoSidedBar.evaluate C X A X z.val := by
  apply (TwoSidedBar.homotopy_differential_eq_iff C X _ ?_).mpr hp
  rw [map_sub, composeThrough_closed C X X T f g]
  have hz := LinearMap.mem_ker.mp (TwoSidedBar.evaluateCycles C X A X z).property
  change C.m.differential X X (TwoSidedBar.evaluate C X A X z.val) = 0 at hz
  rw [hz, sub_self]

end OneSidedTwistedComplex

namespace TwoSidedBar

/-- The diagonal algorithm using only the fixed Hom homotopy makes no change in a minimal
endomorphism complex. Higher coherent corrections may therefore need nonzero cycles. -/
theorem recursiveCurvatureCorrection_eq_of_differential_zero (A : O) {l : ℕ}
    (r : Fin l → Fin l → Q.hom A A) (hd : C.m.differential A A = 0) (n : ℕ) :
    recursiveCurvatureCorrection C A r n = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recursiveCurvatureCorrection, ih]
    funext i j
    simp only [correctCurvatureDiagonal,
      homCohomologyContraction_homotopy_eq_zero C A A hd,
      LinearMap.zero_apply, add_zero, ite_self]

end TwoSidedBar

end JainFirst.AInfinityCategory
