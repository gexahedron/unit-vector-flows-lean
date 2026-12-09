module

public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Pairwise.BoundaryWindingParity

/-! Winding marks of the actual global strip boundaries.  The first torus
longitude is evaluated on the literal compactified strip map. -/

@[expose] public noncomputable section

open Set TauCeti

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights SphereCylinder BoundaryWindingParity

set_option backward.isDefEq.respectTransparency false
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual first longitude of the native product of equators. -/
def nativeFirstLongitude : C(nativeLabels true, Circle) :=
  ⟨fun p ↦ longitude ⟨p.val.1, by
      have hp : (p.val.1 : Vec3) 2=0 := p.property 0
      rw [hp]; norm_num⟩,
    continuous_longitude.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun p ↦ by
        have hp : (p.val.1 : Vec3) 2=0 := p.property 0
        change (p.val.1 : Vec3) 2 ∈ Ioo (-1 : ℝ) 1
        rw [hp]; norm_num))⟩

/-- The same longitude in the additive angle circle, used for winding. -/
def nativeFirstAngle : C(nativeLabels true, AddCircle (2 * Real.pi)) :=
  ⟨fun p ↦ AddCircle.homeomorphCircle'.symm (nativeFirstLongitude p),
    AddCircle.homeomorphCircle'.symm.continuous.comp nativeFirstLongitude.continuous⟩

/-- The first coordinate of both clean circles has the displayed real longitude. -/
theorem circleMap_axisPoint_first (other : Bool) (q : ℝ) :
    (circleMap other (axisPoint q)).1=point zeroHeight (Circle.exp q) := by
  have h := congrArg Prod.fst (ambientMap_axisPoint_coe q)
  cases other <;> apply Subtype.ext
  · exact h.trans (angleVector_eq_point q zeroHeight)
  · exact h.trans (angleVector_eq_point q zeroHeight)

theorem nativeFirstLongitude_axisPoint (other : Bool) (q : ℝ)
    (h : circleMap other (axisPoint q) ∈ nativeLabels true) :
    nativeFirstLongitude ⟨circleMap other (axisPoint q),h⟩=Circle.exp q := by
  change longitude ⟨(circleMap other (axisPoint q)).1,_⟩=Circle.exp q
  have he : (⟨(circleMap other (axisPoint q)).1,by
      have hp : ((circleMap other (axisPoint q)).1 : Vec3) 2=0 := h 0
      rw [hp]; norm_num⟩ : Nonpolar)=pointNonpolar zeroHeight (Circle.exp q) :=
    Subtype.ext (circleMap_axisPoint_first other q)
  rw [he,longitude_pointNonpolar]

theorem nativeFirstAngle_axisPoint (other : Bool) (q : ℝ)
    (h : circleMap other (axisPoint q) ∈ nativeLabels true) :
    nativeFirstAngle ⟨circleMap other (axisPoint q),h⟩=(q : AddCircle (2*Real.pi)) := by
  change AddCircle.homeomorphCircle'.symm (nativeFirstLongitude _)=_
  rw [nativeFirstLongitude_axisPoint]
  rw [← AddCircle.homeomorphCircle'_apply_mk]
  exact AddCircle.homeomorphCircle'.symm_apply_apply _

/-- The actual common torus endpoints of the global strips. -/
def globalArcTorusPoint (other input : Bool) : nativeLabels true :=
  ⟨globalArcEndPoint other input, by
    rw [← globalEquators_eq_nativeLabels]
    exact (globalArcEndPoint_boundaries other input).2⟩

/-- The upper boundary of a literal compactified global strip, directed from
its compactification's zero end to its one end. -/
def globalArcTorusPath (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Path (globalArcTorusPoint other false) (globalArcTorusPoint other true) where
  toFun s := ⟨(labelledGlobalArcStrip other negative ε hε).map (s,1),
    (labelledGlobalArcStrip other negative ε hε).atUpper s⟩
  continuous_toFun :=
    ((globalArcMap other negative ε hε).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (globalArcMap_start other negative ε hε 1)
  target' := Subtype.ext (globalArcMap_finish other negative ε hε 1)

/-- This longitude is computed from the actual global boundary map. -/
theorem globalArcTorusPath_angle (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (s : ChordInterval) :
    nativeFirstAngle (globalArcTorusPath other negative ε hε s)=
      ((flatArc negative ε hε (s,1)).1 : AddCircle (2*Real.pi)) :=
  nativeFirstAngle_axisPoint other _ _

/-- A real lift of the first longitude of the actual strip boundary. -/
def globalArcAngleLift (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Path (0 : ℝ) (arcEnd negative) where
  toFun s := (flatArc negative ε hε (s,1)).1
  continuous_toFun := (flatArc negative ε hε).continuous.fst.comp
    (continuous_id.prodMk continuous_const)
  source' := congrArg Prod.fst (flatArc_start negative ε hε 1)
  target' := congrArg Prod.fst (flatArc_finish negative ε hε 1)

theorem globalArcEnd_angle (negative : Bool) :
    ((arcEnd negative : ℝ) : AddCircle (2*Real.pi))=
      semicirclePoint (2*Real.pi) true := by
  cases negative
  · congr 1
    dsimp [arcEnd,semicirclePoint]
    ring
  · change ((-Real.pi : ℝ) : AddCircle (2*Real.pi))=
      (((2*Real.pi)/2 : ℝ) : AddCircle (2*Real.pi))
    rw [show -Real.pi=(2*Real.pi)/2-(2*Real.pi) by ring,
      AddCircle.coe_sub,AddCircle.coe_period,sub_zero]

/-- The actual first longitude, with the common circle endpoints identified. -/
def globalArcAnglePath (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Path (semicirclePoint (2*Real.pi) false) (semicirclePoint (2*Real.pi) true) :=
  ((globalArcAngleLift negative ε hε).map
    (AddCircle.continuous_mk' (2*Real.pi))).cast (by simp [semicirclePoint])
      (globalArcEnd_angle negative).symm

theorem globalArcAnglePath_eq_boundary (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (s : ChordInterval) :
    globalArcAnglePath negative ε hε s=
      nativeFirstAngle (globalArcTorusPath other negative ε hε s) :=
  (globalArcTorusPath_angle other negative ε hε s).symm

/-- The actual boundary is homotopic to its corresponding semicircle; its
nonlinear parametrization does not enter the winding calculation. -/
theorem globalArcAnglePath_homotopic (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (globalArcAnglePath negative ε hε).Homotopic
      (if negative then negativeSemicircle (2*Real.pi) else positiveSemicircle (2*Real.pi)) := by
  have h := projected_paths_homotopic (p := 2*Real.pi)
    (globalArcAngleLift negative ε hε) (Path.segment (0 : ℝ) (arcEnd negative))
  have hc := h.pathCast
    (show semicirclePoint (2*Real.pi) false=((0 : ℝ) : AddCircle (2*Real.pi)) by
      simp [semicirclePoint]) (globalArcEnd_angle negative).symm
  convert hc using 1
  · rfl
  · cases negative
    · ext s
      change (((2*Real.pi)*(s : ℝ)/2 : ℝ) : AddCircle (2*Real.pi)) =
        ((AffineMap.lineMap (0 : ℝ) Real.pi (s : ℝ) : ℝ) : AddCircle (2*Real.pi))
      congr 1
      rw [AffineMap.lineMap_apply_ring]
      ring
    · ext s
      change ((-(2*Real.pi)*(s : ℝ)/2 : ℝ) : AddCircle (2*Real.pi)) =
        ((AffineMap.lineMap (0 : ℝ) (-Real.pi) (s : ℝ) : ℝ) : AddCircle (2*Real.pi))
      congr 1
      rw [AffineMap.lineMap_apply_ring]
      ring

/-- The two actual strips on either common circle have complementary winding
marks for every choice of endpoint reference paths. -/
theorem globalArcAnglePath_marks_sum_one (ε : ℝ) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi))
      (semicirclePoint (2*Real.pi) b)) :
    mark (i := false) (j := true) reference (globalArcAnglePath false ε hε)+
      mark (i := false) (j := true) reference (globalArcAnglePath true ε hε)=1 := by
  rw [mark_homotopic reference (globalArcAnglePath_homotopic false ε hε),
    mark_homotopic reference (globalArcAnglePath_homotopic true ε hε)]
  exact semicircle_marks_sum_one reference

/-- Winding parity of the first coordinate of the literal upper boundary. -/
def globalArcOddMark (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi))
      (semicirclePoint (2*Real.pi) b)) : Bool :=
  oddMark (i := false) (j := true) reference (globalArcAnglePath negative ε hε)

/-- Reversing the compactification boundary to the input-to-output direction
preserves the actual winding parity. -/
theorem globalArcOddMark_reverse (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi))
      (semicirclePoint (2*Real.pi) b)) :
    oddMark (i := true) (j := false) reference (globalArcAnglePath negative ε hε).symm=
      globalArcOddMark negative ε hε reference := by
  simp only [oddMark,mark_symm,globalArcOddMark]

theorem globalArcOddMark_opposite (ε : ℝ) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi))
      (semicirclePoint (2*Real.pi) b)) :
    globalArcOddMark false ε hε reference=!(globalArcOddMark true ε hε reference) := by
  unfold globalArcOddMark
  rw [oddMark_homotopic reference (globalArcAnglePath_homotopic false ε hε),
    oddMark_homotopic reference (globalArcAnglePath_homotopic true ε hε)]
  exact semicircle_oddMarks_opposite reference

end JainFirst.Pairwise.TrineAmbient
