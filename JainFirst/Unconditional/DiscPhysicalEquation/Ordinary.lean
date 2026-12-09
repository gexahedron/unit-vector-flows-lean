module

public import JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryNative
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredOperator
import all JainFirst.NativeInterface.V2.Strips

/-! Physical equation for every regional zero of the SAME original W
ordinary disc-face section, including the empty stage. Only its inherited
physical smoothness is used; no coordinate regularity, native Strip,
energy, replacement tube or equation assumption is supplied. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscPhysicalEquation

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight DiscNonlinear
open DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume : Measure Point).restrict openStrip)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- Every smooth physical measured zero solves the original equation on
the entire open strip. The same theorem includes `s = ∅`, with its actual
selected base axes and unchanged original Hamiltonian. -/
theorem ordinary_regional_zero_equation
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.ordinaryMeasured s c node ε hε
    ∀ d : FaceConformalW1p c.2.1 node ε δ Q.native.chart.planes,
      d ∈ Q.region → Q.equation d = 0 →
      ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞
        (stripMap (Q.map d)) Floer.closedStrip →
      ∀ z ∈ openStrip, stripResidual (P.data s) (Q.map d) z = 0 := by
  let Q := W.ordinaryMeasured s c node ε hε
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let A := retainedNativeDiscAxes G φ axes εL s
  let T := ((W.ordinary s).frames c).transport node ε hε
  dsimp only
  intro d hd hz hSmooth
  let u := Q.sourceEquiv.symm d
  have hu : u ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hd
  have hu0 : Q.native.chart.sectionMap u = 0 :=
    (Q.equation_eq_zero_iff_native d).1 hz
  have hWeak := Q.native.weak_section u hd
  rw [hu0] at hWeak
  have hZero : ∀ᵐ z ∂μ, (u.val z).2.1 +
      Q.native.tube.pairPrincipalInFrame (P.data s) z (Q.native.tube.fullBoundedValue u z)
        (u.val z).2.2 +
      Real.exp (δ * |z.1|) •
        Q.native.tube.pairZerothResidualInFrame (P.data s) z (Q.native.tube.fullBoundedValue u z) = 0 :=
    hWeak.symm.trans (Lp.coeFn_zero _ _ _)
  have hMap : Q.native.tube.map u = Q.map d := congrFun Q.native.map_eq u
  have hSmoothNative : ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞
      (stripMap (Q.native.tube.map u)) Floer.closedStrip := by
    rw [hMap]
    exact hSmooth
  have hP : Q.native.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ A m T :=
    ((W.ordinary s).rows c node ε hε).property.2.1
  have hTube : Q.native.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ A m T :=
    ((W.ordinary s).rows c node ε hε).property.2.2.1
  have hEquation := ordinary_native_zero_equation G φ A m T Q.native.tube hP hTube
    (P.data s) (mixedStageCompatibleCore_chordVectorField A
      (retainedNativeDiscAxes_hamiltonian hw c.1)) hw.1.le u hu hZero hSmoothNative
  rwa [hMap] at hEquation

end JainFirst.Unconditional.DiscPhysicalEquation
