module

public import JainFirst.Floer.V3.PositiveCounts
public import JainFirst.Floer.SplitProductCounts
public import JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.NativeInterface.V2.UnitBoundary

/-! The original positive-count category evaluates on unary chord generators
as the weighted count of its literal native rigid fibre. -/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)

/-- The positive-arity finiteness witness gives the actual native unary fibre. -/
theorem positiveRigidFiniteness_unary (fR : Floer.V3.PositiveRigidFiniteness D)
    (a b : O) (input output : D.Generators a b) :
    Finite (D.Rigid ![a,b] (unaryInputs D a b input) output) := by
  exact fR 0 ![a,b] (unaryInputs D a b input) output

variable {k : Type} [Field k] [CharP k 2] [∀ a b, Fintype (D.Generators a b)]
  (fR : Floer.V3.PositiveRigidFiniteness D)
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hdegree : Floer.V3.CountParity D fR) (hboundary : Floer.V3.WeightedBoundary D fR w)
  (a b : O) (input output : D.Generators a b)

local notation "C" => Floer.V3.monotoneCategory D fR w hdegree hboundary
local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input

/-- One matrix entry of the original differential is the finite weighted count
on the same native unary fibre. -/
theorem monotoneCategory_unary_entry_weightedCount :
    let := positiveRigidFiniteness_unary D fR a b input output
    ((C).m.differential a b (Finsupp.single input 1)) output =
      weightedCount (fun q : D.Rigid X x output ↦
        D.moduliClass X x output (rigidPoint D X x output q)) (characterValue w) := by
  classical
  let := positiveRigidFiniteness_unary D fR a b input output
  change (((Floer.V3.monotoneCounts D fR w).operations D.degree).differential
    a b (Finsupp.single input 1)) output = _
  erw [ParityLinearQuiver.Operations.differential, MultilinearMap.curryRight_apply]
  have hInput : Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single input (1 : k)) =
      fun i : Fin 1 ↦ Finsupp.single (x i) 1 := by
    funext i
    fin_cases i
    rfl
  erw [hInput, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  change FloerCountData.weightSpecialization w
    (modTwoClassCount (fun q : D.Rigid X x output ↦
      D.moduliClass X x output (rigidPoint D X x output q))) = _
  simp only [modTwoClassCount, weightedCount, characterValue, map_sum,
    FloerCountData.weightSpecialization_single, map_one, one_mul]

/-- The same weighted count is the entry of the actual Hom complex in
adjacent parities. -/
theorem monotoneCategory_homComplex_unary_entry_weightedCount {p : ZMod 2}
    (hp : D.degree a b input = p) :
    let := positiveRigidFiniteness_unary D fR a b input output
    let e : ((FloerCountData.cochainQuiver (R := k) D.degree).grading a b).piece p :=
      ⟨Finsupp.single input 1, Finsupp.single_mem_supported k 1
        (show input ∈ {g | D.degree a b g = p} from hp)⟩
    (show ((FloerCountData.cochainQuiver (R := k) D.degree).grading a b).piece (p + 1) from
      ((C).homComplex a b).d p (p + 1) e).val output =
      weightedCount (fun q : D.Rigid X x output ↦
        D.moduliClass X x output (rigidPoint D X x output q)) (characterValue w) := by
  dsimp only
  rw [(C).homComplex_d_apply a b p]
  exact monotoneCategory_unary_entry_weightedCount D fR w hdegree hboundary a b input output

end JainFirst.NativeInterface.V2
