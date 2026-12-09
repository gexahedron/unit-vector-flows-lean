module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrineTraceTwoCoordinates
public import JainFirst.J0TriangleRotations
public import JainFirst.Unconditional.PSS.NarySplitVertex
import all JainFirst.TrineHolomorphicDisc

/-! Restore the actual first sphere point, including at the infinity-chart
centre, and witness the literal native lower block at the canonical trine. -/

@[expose] public noncomputable section

open Complex Function Matrix Set TauCeti
open scoped MatrixGroups Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Homogeneous interpolation fixes the actual first point, not just its
inverted-chart reading (which is also zero away from the chart's source). -/
theorem canonical_first_actual {w : C3} (hw : goodImage w) :
    let r := trineDiscScale
    let A := GeneralLinearGroup.mkOfDetNeZero (interpolant r w)
      (det_interpolant_ne trineDiscScale_ne_zero hw)
    A • (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source ∧
      A • (OnePoint.infty : OnePoint ℂ) = OnePoint.invChart.symm w.1 := by
  dsimp only
  let r := trineDiscScale
  let hdet := det_interpolant_ne trineDiscScale_ne_zero hw
  let A := GeneralLinearGroup.mkOfDetNeZero (interpolant r w) hdet
  have hxy : (![1,w.1] : Fin 2 → ℂ) ≠ 0 := by
    intro e
    have := congrFun e 0
    exact one_ne_zero (by simpa only [Matrix.cons_val_zero,Pi.zero_apply] using this)
  have he := collisionInterpolationMatrix_smul_infty r 1 w.1 w.2.1 w.2.2
    (w.2.1-w.2.2) hw.1 hxy hdet
  have hsrc : A • (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
    rw [show A • (OnePoint.infty : OnePoint ℂ) = _ from he]
    apply (OnePoint.equivProjectivization_symm_mk_mem_invChart_source_iff hxy).2
    simp
  refine ⟨hsrc,?_⟩
  have hr : OnePoint.invChart (A • (OnePoint.infty : OnePoint ℂ)) = w.1 :=
    (canonical_actions hw).1
  exact (OnePoint.invChart.left_inv hsrc).symm.trans (congrArg OnePoint.invChart.symm hr)

def canonicalRoundTriangle : Floer.triangle :=
  ⟨roundTrineDisc 1,trineDisc_boundary 1 (by simp)⟩

def carryToCanonical (p : Floer.triangle) : Floer.TriangleRotationGroup :=
  Classical.choose (Floer.exists_triangleProjectiveRotationPoint_eq p canonicalRoundTriangle)

/-- This uses the rotation of the supplied actual ordered trine, not another
trine or a rotation sampled on changing neighbourhood points. -/
theorem carryToCanonical_centre (p : Floer.triangle) :
    riemannTrineToRound.symm (Floer.triangleProjectiveRotation (carryToCanonical p) p.val) =
      ((OnePoint.infty : OnePoint ℂ), (trineDiscScale : OnePoint ℂ),
        ((-trineDiscScale : ℂ) : OnePoint ℂ)) := by
  have hp := Classical.choose_spec (Floer.exists_triangleProjectiveRotationPoint_eq p canonicalRoundTriangle)
  have he := congrArg (fun x : Floer.triangle ↦ x.val) hp
  change Floer.triangleProjectiveRotation (carryToCanonical p) p.val = roundTrineDisc 1 at he
  rw [he]
  change riemannTrineToRound.symm (riemannTrineToRound (trineDisc 1)) = _
  rw [Homeomorph.symm_apply_apply]
  simp only [trineDisc,mul_one]

variable {V E : Type} [Fintype E] {G : Graph V E}
  (φ : ∀ i, Fin 3 ≃ G.Incident i)

/-- The chosen rotation can be instantiated from the literal graph support. -/
def originalLowerBlock (x : Dart E → UnitSphere) (hx : x ∈ G.vertexConstraint) (i : V) :
    Floer.triangle := by
  let b := PSS.blockRestrict (PSS.vertexDartEquiv G φ) i x
  have h : b ∈ trine := (PSS.mem_vertexConstraint_iff G φ x).1 hx i
  refine ⟨(b 0, b 1, b 2), (trineMomentCoordinates_eq_zero_iff_mem_trine _).2 ?_⟩
  have he : (![b 0, b 1, b 2] : Fin 3 → UnitSphere) = b := by
    funext j
    fin_cases j <;> rfl
  change (![b 0, b 1, b 2] : Fin 3 → UnitSphere) ∈ trine
  rwa [he]

theorem originalLowerBlock_infty_in_source (x : Dart E → UnitSphere) (hx : x ∈ G.vertexConstraint)
    (i : V) :
    let p := originalLowerBlock φ x hx i
    let q := riemannTrineToRound.symm (Floer.triangleProjectiveRotation (carryToCanonical p) p.val)
    q.1 = (OnePoint.infty : OnePoint ℂ) ∧ q.1 ∈ OnePoint.invChart.source ∧
      OnePoint.invChart q.1 = 0 := by
  dsimp only
  rw [carryToCanonical_centre]
  simp

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.canonical_first_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.canonical_first_actual

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.originalLowerBlock_infty_in_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.originalLowerBlock_infty_in_source
