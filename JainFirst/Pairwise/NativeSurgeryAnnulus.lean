module

public import JainFirst.Pairwise.EdgeCircleLift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Concrete native attaching annuli

The two attaching maps are the actual torus and antidiagonal restrictions
of the native sphere-cylinder lift. Both are proved closed embeddings.
-/

namespace JainFirst.Pairwise.NativeSurgeryHandle
noncomputable section
open Set Topology SphereCylinder EdgeCircleLift
open scoped unitInterval ContinuousMap

abbrev Torus := Circle × Circle
abbrev Annulus := Circle × I

/-- A fixed compact interval inside the corrected local surgery chart. -/
def collarCoordinate (t : I) : ℝ := (2 * (t : ℝ) - 1) / 4

theorem collarCoordinate_bound (t : I) : collarCoordinate t ∈ Icc (-1/4 : ℝ) (1/4) := by
  constructor <;> dsimp [collarCoordinate] <;> linarith [t.property.1,t.property.2]

def collarHeight (t : I) : Height :=
  ⟨collarCoordinate t / 2, by
    have hb := collarCoordinate_bound t
    constructor <;> linarith [hb.1,hb.2]⟩

def equatorHeight : Height := ⟨0, by norm_num⟩

@[simp] theorem negHeight_equator : negHeight equatorHeight = equatorHeight :=
  Subtype.ext (neg_zero)

/-- The actual phase band in the product equator torus. -/
def torusAttach : C(Annulus, Torus) :=
  ⟨fun p => ((-Circle.exp (2 * collarCoordinate p.2)) * p.1,p.1), by
    dsimp [collarCoordinate]
    fun_prop⟩

/-- The native sphere-cylinder parametrization as a continuous map. -/
def sphereCylinderMap : C(Height × Circle, UnitSphere) :=
  ⟨fun z => point z.1 z.2, EdgeCircleLift.continuous_point⟩

/-- The actual compact latitude band in the second sphere of the antidiagonal.
Its reduced height is minus the torus phase coordinate, as in the trace faces. -/
def sphereAttach : C(Annulus, UnitSphere) :=
  sphereCylinderMap.comp ⟨fun p => (collarHeight p.2,p.1), by
    have hh : Continuous (fun p : Annulus => collarHeight p.2) := by
      apply Continuous.subtype_mk
      dsimp [collarHeight,collarCoordinate]
      fun_prop
    exact hh.prodMk continuous_fst⟩

theorem torusAttach_injective : Function.Injective torusAttach := by
  rintro ⟨v,t⟩ ⟨w,s⟩ he
  have hv : v = w := congrArg Prod.snd he
  subst w
  have he1 : (-Circle.exp (2*collarCoordinate t)) * v =
      (-Circle.exp (2*collarCoordinate s)) * v := congrArg Prod.fst he
  have hphase : Circle.exp (2*collarCoordinate t) = Circle.exp (2*collarCoordinate s) := by
    apply neg_injective
    exact mul_right_cancel he1
  have ht := collarCoordinate_bound t
  have hs := collarCoordinate_bound s
  have hc : 2*collarCoordinate t = 2*collarCoordinate s :=
    Circle.exp_injOn_Icc (a := -(1:ℝ)) (b := 1) (by linarith [Real.two_le_pi])
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
      ⟨by linarith [hs.1],by linarith [hs.2]⟩ hphase
  have hts : t = s := by
    apply Subtype.ext
    dsimp [collarCoordinate] at hc
    linarith
  cases hts
  rfl

theorem sphereAttach_injective : Function.Injective sphereAttach := by
  rintro ⟨v,t⟩ ⟨w,s⟩ he
  have hh := congrArg (fun p : UnitSphere => (p : Vec3) 2) he
  change collarCoordinate t / 2 = collarCoordinate s / 2 at hh
  have hts : t = s := by
    apply Subtype.ext
    dsimp [collarCoordinate] at hh
    linarith
  cases hts
  have hv : v = w := point_injective (collarHeight t) he
  cases hv
  rfl

theorem isClosedEmbedding_torusAttach : IsClosedEmbedding torusAttach :=
  torusAttach.continuous.isClosedEmbedding torusAttach_injective

theorem isClosedEmbedding_sphereAttach : IsClosedEmbedding sphereAttach :=
  sphereAttach.continuous.isClosedEmbedding sphereAttach_injective

/-- The whole native product equator torus. -/
def torusAmbient : C(Torus, UnitSphere × UnitSphere) :=
  (sphereCylinderMap.comp ⟨fun p => (equatorHeight,p.1), by fun_prop⟩).prodMk
    (sphereCylinderMap.comp ⟨fun p => (equatorHeight,p.2), by fun_prop⟩)

/-- The whole native antidiagonal, including both poles. -/
def sphereAmbient : C(UnitSphere, UnitSphere × UnitSphere) :=
  ⟨fun p => (⟨-(p : Vec3), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg]
      exact mem_sphere_zero_iff_norm.mp p.property)⟩,p), by
    exact (continuous_subtype_val.neg.subtype_mk _).prodMk continuous_id⟩

/-- The torus attaching annulus is exactly the zero-height native lift. -/
theorem torusAttach_native_lift (a : Annulus) :
    torusAmbient (torusAttach a) =
      (EdgeCircleLift.lift (equatorHeight,-Circle.exp (2*collarCoordinate a.2)) a.1).val := by
  apply Prod.ext
  · rfl
  · change point equatorHeight a.1 = point (negHeight equatorHeight) a.1
    rw [negHeight_equator]

/-- The sphere attaching annulus is exactly the relative-phase minus-one lift. -/
theorem sphereAttach_native_lift (a : Annulus) :
    sphereAmbient (sphereAttach a) =
      (EdgeCircleLift.lift (negHeight (collarHeight a.2),-1) a.1).val := by
  apply Prod.ext
  · apply Subtype.ext
    change -(point (collarHeight a.2) a.1 : Vec3) =
      ((EdgeCircleLift.lift (negHeight (collarHeight a.2),-1) a.1).val.1 : Vec3)
    simpa [EdgeCircleLift.lift,negHeight] using
      ((lift_antidiagonal_iff (negHeight (collarHeight a.2),-1) a.1).mpr rfl).symm
  · change point (collarHeight a.2) a.1 =
      point (negHeight (negHeight (collarHeight a.2))) a.1
    simp [negHeight]

theorem torusAmbient_injective : Function.Injective torusAmbient := by
  intro p q h
  exact Prod.ext (point_injective equatorHeight (congrArg Prod.fst h))
    (point_injective equatorHeight (congrArg Prod.snd h))

theorem sphereAmbient_injective : Function.Injective sphereAmbient := by
  intro p q h
  exact congrArg Prod.snd h

theorem isClosedEmbedding_torusAmbient : IsClosedEmbedding torusAmbient :=
  torusAmbient.continuous.isClosedEmbedding torusAmbient_injective

theorem isClosedEmbedding_sphereAmbient : IsClosedEmbedding sphereAmbient :=
  sphereAmbient.continuous.isClosedEmbedding sphereAmbient_injective

end
end JainFirst.Pairwise.NativeSurgeryHandle
