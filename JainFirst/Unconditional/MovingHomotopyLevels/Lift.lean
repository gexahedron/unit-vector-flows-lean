module

public import JainFirst.Unconditional.MovingHomotopyLevels.Window
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyReadback
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! Straighten both boundary labels at the actual family parameter and record that parameter as a constant coordinate. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open _root_.JainFirst.Pairwise hiding closedStrip
open ContinuationHomotopySmallEnergy Floer Floer.V4 Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ, R2) IG)
local notation "X" => (R2 × (R2 × M))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιp" => Prod.map (id : R2 → R2) ιg
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

def straight (a : ℝ) (w : R2 → M) : R2 → X :=
  frozenFamilyLift a (parameterStraightenedGraph W κ hκ a w)

def undo (p : X) : X := (p.1,parameterGauge W κ hκ p.1.1 p.2)

theorem undo_smooth : ContMDiff IP IP ∞ (undo (F := F) W κ hκ) :=
  contMDiff_fst.prodMk ((parameterGauge_jointSmooth W κ hκ).comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

theorem undo_straight (a : ℝ) (w : R2 → M) :
    undo W κ hκ ∘ straight W κ hκ a w = lifted a 0 w := by
  funext z
  exact Prod.ext rfl ((parameterStraightenedGraph_recover W κ hκ a w z).trans (by
    simp [lifted,frozenFamilyLift]))

theorem straight_smooth (a : ℝ) {w : R2 → M}
    (hw : ContMDiffOn IR I ∞ w closedStrip) :
    ContMDiffOn IR IP ∞ (straight W κ hκ a w) closedStrip :=
  frozenFamilyLift_smooth_on
    ((parameterGauge W κ hκ a).symm.contMDiff.comp_contMDiffOn (contMDiffOn_id.prodMk hw)) a

theorem straight_equation (hf : (form).IsNondegenerate) (D : SmoothFamily form)
    (a : ℝ) {w : R2 → M} {z : R2} (hw : MDifferentiableAt IR I w z)
    (he : ContinuationEquationAt (D.data a) w z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((frozenFamilyStructure (gaugedGraphFamily W κ hκ hf D)).almostComplexStructureAt
        (straight W κ hκ a w z))
      (mfderiv IR IP (straight W κ hκ a w) z).toLinearMap := by
  have hd : MDifferentiableAt IR IG (parameterStraightenedGraph W κ hκ a w) z :=
    ((parameterGauge W κ hκ a).symm.contMDiff.mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_id.prodMk hw)
  apply frozenFamilyLift_holomorphic _ hd
  have h := parameterStraightenedGraph_equation W κ hκ hf D a hw he
  rw [isComplexLinearMap_stdComplexLine_iff] at h ⊢
  simp only [ContinuousLinearMap.coe_coe,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  exact h.trans (gaugedGraphFamily_apply W κ hκ hf D
    ((a,0),parameterStraightenedGraph W κ hκ a w z)
      (mfderiv IR IG (parameterStraightenedGraph W κ hκ a w) z stdComplexLineReal)).symm

theorem straight_values {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {w : ℕ → R2 → M} {v : R2 → M} {U : Set R2} (hv : ContinuousOn v U)
    (hval : TendstoLocallyUniformlyOn w v atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ straight W κ hκ (a n) (w n))
      (straight W κ hκ a₀ v) atTop U := by
  let G (p : X) : X := (p.1,(parameterGauge W κ hκ p.1.1).symm p.2)
  have hG : ContMDiff IP IP ∞ G :=
    contMDiff_fst.prodMk ((parameterGauge_inverse_jointSmooth W κ hκ).comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hl := lifted_values ha (tendsto_const_nhds (x := (0 : ℝ))) hval
  simp only [lifted,show ((0,0) : R2) = 0 from rfl,add_zero] at hl
  let f (z : R2) := ((a₀,(0:ℝ)),z,v z)
  have hf : ContinuousOn f U := continuousOn_const.prodMk (continuousOn_id.prodMk hv)
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hl ⊢
  intro ε hε z hz
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (hG.continuous.continuousAt (x := f z)) (ε/2) (half_pos hε)
  obtain ⟨B,hB,h⟩ := hl (δ/2) (half_pos hδ) z hz
  have hf' := (hf z hz).eventually (Metric.ball_mem_nhds (f z) (half_pos hδ))
  refine ⟨_,inter_mem hB hf',?_⟩
  filter_upwards [h] with n hn y hy
  have h₁ : dist (f y) (f z) < δ/2 := hy.2
  have h₂ : dist (f y) ((a n,0),y,w n y) < δ/2 := hn y hy.1
  have h₃ : dist ((a n,0),y,w n y) (f z) < δ := by
    refine lt_of_le_of_lt (dist_triangle _ (f y) _) ?_
    rw [dist_comm _ (f y)]
    linarith
  exact lt_of_le_of_lt (dist_triangle (G (f y)) (G (f z)) (G ((a n,0),y,w n y)))
    (by rw [dist_comm (G (f z))]; exact (add_lt_add
      (hd (h₁.trans (half_lt_self hδ))) (hd h₃)).trans_eq
          (add_halves ε))

end JainFirst.Unconditional.MovingHomotopyLevels
