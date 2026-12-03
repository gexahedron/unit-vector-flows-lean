module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
public import JainFirst.Native.SliceTorusBubbles
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.EquatorDisc
import all JainFirst.EquatorTorusDisc
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductConstantEquator

/-! The selected exact original integral round Clifford class has a
continuous section of literal normalized marked representatives, and its
entire actual native quotient is read by one boundary evaluation. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "v₀" => ((0 : Fin 3), false)

/-- The selected genuinely moving inner hemisphere class in coordinate zero. -/
def roundTorusMovingHemisphereDiscClass : DiscClass T := Torus.hemisphere v₀

local notation "B" => roundTorusMovingHemisphereDiscClass
local notation "M" => MarkedDisc (L := T) J₀ 1 B
local notation "Q" => DiscModuli (L := T) J₀ 1 B
local notation "S" => roundTorusMovingHemisphereDiscSpherePoint
/-- Actual Clifford brane coordinate of the selected evaluation point. -/
def roundTorusMovingHemisphereDiscPointCoordinates (p : T) : Fin 3 → Circle := Torus.pointCoordinates p

local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p

theorem roundTorusMovingHemisphereDiscClass_maslov : Torus.maslov B = 2 := Torus.maslov_hemisphere v₀

/-- Literal standard normalized representative through the given actual
point of the round lower Clifford brane, with mark one. -/
def roundTorusMovingHemisphereDiscMarkedReference (p : T) : M :=
  { map := Torus.standardDisc v₀ a(p)
    class_eq := Torus.standardDisc_class v₀ a(p)
    mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }

@[simp] theorem roundTorusMovingHemisphereDiscMarkedReference_mark (p : T) :
    (roundTorusMovingHemisphereDiscMarkedReference p).mark 0 = ⟨1, by simp⟩ := by
  unfold roundTorusMovingHemisphereDiscMarkedReference
  rfl

theorem roundTorusMovingHemisphereDiscMarkedReference_map (p : T) (z : ℂ) (i : Fin 3) :
    (roundTorusMovingHemisphereDiscMarkedReference p).map.val z i =
      S (if i = 0 then (a(p) 0 : ℂ) * z else (a(p) i : ℂ)) := by
  change (potentialSphereCoordinates (Fin 3)).symm
    ((EquatorTorusDisc.standardThrough v₀ a(p)).map z) i = _
  rw [potentialSphereCoordinates_symm_apply]
  have hS (x : ℂ) : S x = OnePoint.homeomorphSphere (x : OnePoint ℂ) :=
    roundRiemannSphere_apply (x : OnePoint ℂ)
  rw [hS]
  apply congrArg OnePoint.homeomorphSphere
  by_cases hi : i = 0
  · subst i
    simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_true, EquatorDisc.standard_apply,
      hemisphereChart, OnePoint.affineChart_symm_apply]
    rw [ite_eq_right (by decide : ¬ false = true)]
  · simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_eq_right hi, EquatorDisc.const]

theorem roundTorusMovingHemisphereDiscMarkedReference_eval (p : T) :
    DiscModuli.eval 0 (Quotient.mk _ (roundTorusMovingHemisphereDiscMarkedReference p) : Q) = p :=
  Subtype.ext (Torus.standardDisc_eval v₀ p)

private theorem continuous_roundTorusMovingHemisphereDiscPointCoordinates :
    Continuous (roundTorusMovingHemisphereDiscPointCoordinates : T → Fin 3 → Circle) := by
  unfold roundTorusMovingHemisphereDiscPointCoordinates Torus.pointCoordinates
  apply (equatorTorusHomeomorph 3).symm.continuous.comp
  unfold Torus.complexPoint
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦ OnePoint.homeomorphSphere.symm.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_roundTorusMovingHemisphereDiscMarkedReference :
    Continuous (roundTorusMovingHemisphereDiscMarkedReference : T → M) := by
  apply (continuous_induced_rng (f := fun u : M ↦ (u.map.val.closedMap, u.mark.toFun))).2
  apply Continuous.prodMk _ continuous_const
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  have ha (j : Fin 3) : Continuous (fun x : T × closedDisc ↦ (a(x.1) j : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp
      (continuous_roundTorusMovingHemisphereDiscPointCoordinates.comp continuous_fst))
  have hz : Continuous (fun x : T × closedDisc ↦ (x.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hS : Continuous S := contMDiff_roundTorusMovingHemisphereDiscSpherePoint.continuous
  change Continuous (fun x : T × closedDisc ↦ (roundTorusMovingHemisphereDiscMarkedReference x.1).map.val x.2 i)
  simp_rw [roundTorusMovingHemisphereDiscMarkedReference_map]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact hS.comp ((ha 0).mul hz)
  · simp only [ite_eq_right hi]
    exact hS.comp (ha i)

private theorem roundTorusMovingHemisphereDiscMarkedEval_injective :
    Injective (DiscModuli.eval 0 : Q → T) := by
  intro x y he
  let p := DiscModuli.eval 0 x
  have h := (Torus.subsingleton_classFiber v₀ p).allEq
    (⟨x, rfl⟩ : DiscEvaluationFiber J₀ B p) ⟨y, he.symm⟩
  exact congrArg Subtype.val h

/-- The exact classwise marked quotient including its given topology. -/
def roundTorusMovingHemisphereDiscEvaluationHomeomorph : Q ≃ₜ T where
  toFun := DiscModuli.eval 0
  invFun p := Quotient.mk _ (roundTorusMovingHemisphereDiscMarkedReference p)
  left_inv x := roundTorusMovingHemisphereDiscMarkedEval_injective
    (roundTorusMovingHemisphereDiscMarkedReference_eval (DiscModuli.eval 0 x))
  right_inv := roundTorusMovingHemisphereDiscMarkedReference_eval
  continuous_toFun := continuous_discModuli_eval J₀ B 0
  continuous_invFun := (continuous_quotient_mk'
    (s := MarkedDisc.reparametrization (L := T) J₀ 1 B)).comp
      continuous_roundTorusMovingHemisphereDiscMarkedReference

@[simp] theorem roundTorusMovingHemisphereDiscEvaluationHomeomorph_symm_apply (p : T) :
    roundTorusMovingHemisphereDiscEvaluationHomeomorph.symm p =
      Quotient.mk _ (roundTorusMovingHemisphereDiscMarkedReference p) := by
  unfold roundTorusMovingHemisphereDiscEvaluationHomeomorph
  rfl

end JainFirst.NativeInterface.V2
