module

public import JainFirst.Pairwise.TrineAmbientMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

@[expose] public section

/-! Native smooth inverse charts on two angle branches. The inverse function
 theorem already present in Tau Ceti supplies smoothness of the inverse. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, Plane)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The area identity proves injectivity of the actual native derivative. -/
theorem ambientMap_derivative_injective (z : ambientDomain) :
    Function.Injective (mfderiv IS I₃ ambientMap z) := by
  intro v w hvw
  apply sub_eq_zero.mp
  apply area_separatingLeft
  intro u
  rw [← ambientMap_area z (v-w) u, map_sub, hvw, sub_self]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- The explicit sphere map is a native local diffeomorphism everywhere on its source. -/
theorem ambientMap_localDiffeomorph : IsLocalDiffeomorph IS I₃ ∞ ambientMap := by
  intro z
  apply isLocalDiffeomorphAt_of_injective_mfderiv
    contMDiff_ambientMap.contMDiffOn isOpen_univ (mem_univ z)
    BoundarylessManifold.isInteriorPoint (by simp) (ambientMap_derivative_injective z)
  simp [Space, Plane, Module.finrank_prod]

private theorem anglePoint_eq_point (z : SphereCylinder.angleDomain) :
    SphereCylinder.nativeAnglePoint z =
      SphereCylinder.point ⟨z.val.2, z.property⟩ (Circle.exp z.val.1) := by
  apply Subtype.ext
  exact SphereCylinder.angleVector_eq_point z.val.1 ⟨z.val.2, z.property⟩

/-- Equality in the actual sphere recovers height and longitude exactly. -/
theorem anglePoint_eq_iff (z w : SphereCylinder.angleDomain) :
    SphereCylinder.nativeAnglePoint z = SphereCylinder.nativeAnglePoint w ↔
      z.val.2 = w.val.2 ∧ Circle.exp z.val.1 = Circle.exp w.val.1 := by
  have hinj : Function.Injective (fun p : SphereCylinder.Height × Circle ↦
      SphereCylinder.point p.1 p.2) := by
    intro p q hpq
    apply SphereCylinder.homeomorph.injective
    exact Subtype.ext hpq
  rw [anglePoint_eq_point, anglePoint_eq_point]
  constructor
  · intro h
    have hp := @hinj (⟨z.val.2, z.property⟩, Circle.exp z.val.1)
      (⟨w.val.2, w.property⟩, Circle.exp w.val.1) h
    exact ⟨congrArg (fun p : SphereCylinder.Height × Circle ↦ p.1.val) hp,
      congrArg Prod.snd hp⟩
  · rintro ⟨hheight, hangle⟩
    have hp : (⟨z.val.2, z.property⟩ : SphereCylinder.Height) = ⟨w.val.2, w.property⟩ :=
      Subtype.ext hheight
    rw [hp, hangle]

/-- Branch source: three angle intervals of length less than one turn. -/
def branchSet (lo hi : ℝ) : Set ambientDomain :=
  {z | z.val.1.1 ∈ Ioo lo hi ∧ z.val.2.1.2 ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧
    z.val.2.2.2 ∈ Ioo (-Real.pi/2) (Real.pi/2)}

theorem isOpen_branchSet (lo hi : ℝ) : IsOpen (branchSet lo hi) := by
  exact (isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))

private theorem exp_cancel_offset {a b k : ℝ}
    (h : Circle.exp (a+k) = Circle.exp (b+k)) : Circle.exp a = Circle.exp b := by
  rw [Circle.exp_add, Circle.exp_add] at h
  exact mul_right_cancel h

/-- The restricted explicit map is injective; heights are read first, followed
by the three longitude equalities on the chosen branches. -/
theorem ambientMap_injOn_branchSet (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    InjOn ambientMap (branchSet lo hi) := by
  intro z hz w hw heq
  have h₁ := (anglePoint_eq_iff (firstAngle z) (firstAngle w)).mp (congrArg Prod.fst heq)
  have h₂ := (anglePoint_eq_iff (secondAngle z) (secondAngle w)).mp
    (congrArg (fun p : TrineProduct ↦ p.2.1) heq)
  have h₃ := (anglePoint_eq_iff (thirdAngle z) (thirdAngle w)).mp
    (congrArg (fun p : TrineProduct ↦ p.2.2) heq)
  simp only [firstAngle, secondAngle, thirdAngle, coordinates_apply] at h₁ h₂ h₃
  have ha : z.val.2.1.1 = w.val.2.1.1 := neg_injective h₂.1
  have hc : z.val.2.2.1 = w.val.2.2.1 := neg_injective h₃.1
  have hp : z.val.1.2 = w.val.1.2 := by linarith [h₁.1]
  have hq : z.val.1.1 = w.val.1.1 :=
    Circle.exp_injOn_Icc hlen ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hw.1.1.le, hw.1.2.le⟩ h₁.2
  have hbe : Circle.exp z.val.2.1.2 = Circle.exp w.val.2.1.2 := by
    apply exp_cancel_offset (k := w.val.1.1 +
      TrineAngles.X (-w.val.2.1.1) (-w.val.2.2.1) + 2*Real.pi/3)
    have ht := h₂.2
    rw [ha, hc, hq] at ht
    convert ht using 1 <;> congr 1 <;> ring
  have hde : Circle.exp z.val.2.2.2 = Circle.exp w.val.2.2.2 := by
    apply exp_cancel_offset (k := w.val.1.1 +
      TrineAngles.Y (-w.val.2.1.1) (-w.val.2.2.1) - 2*Real.pi/3)
    have ht := h₃.2
    rw [ha, hc, hq] at ht
    convert ht using 1 <;> congr 1 <;> ring
  have hn : Real.pi/2 - (-Real.pi/2) < 2*Real.pi := by linarith [Real.pi_pos]
  have hb : z.val.2.1.2 = w.val.2.1.2 :=
    Circle.exp_injOn_Icc hn ⟨hz.2.1.1.le, hz.2.1.2.le⟩ ⟨hw.2.1.1.le, hw.2.1.2.le⟩ hbe
  have hd : z.val.2.2.2 = w.val.2.2.2 :=
    Circle.exp_injOn_Icc hn ⟨hz.2.2.1.le, hz.2.2.2.le⟩ ⟨hw.2.2.1.le, hw.2.2.2.le⟩ hde
  exact Subtype.ext (Prod.ext (Prod.ext hq hp) (Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)))

/-- The clean common-circle point in the full coordinate domain. -/
def axisPoint (q : ℝ) : ambientDomain := ⟨((q,0),((0,0),(0,0))), by
  change momenta ((q,0),((0,0),(0,0))) ∈ TrineAngles.domain ∧ _
  norm_num [momenta_apply, TrineAngles.domain, TrineAngles.discriminant]⟩

@[simp] theorem axisPoint_coe (q : ℝ) :
    (axisPoint q : Space) = ((q,0),((0,0),(0,0))) := rfl

instance : Nonempty ambientDomain := ⟨axisPoint 0⟩

/-- A genuine smooth chart with the actual image as target; its inverse is
constructed by the existing local inverse theorem and proved injectivity. -/
def branchChart (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  (show IsLocalDiffeomorphOn IS I₃ ∞ ambientMap (branchSet lo hi) from
    fun x ↦ ambientMap_localDiffeomorph x.val).partialDiffeomorphOfInjOn
      (isOpen_branchSet lo hi) (ambientMap_injOn_branchSet lo hi hlen)

@[simp] theorem branchChart_source (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    (branchChart lo hi hlen).source = branchSet lo hi := by
  simp only [branchChart, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]

@[simp] theorem branchChart_target (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    (branchChart lo hi hlen).target = ambientMap '' branchSet lo hi := by
  simp only [branchChart, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]

@[simp] theorem branchChart_apply (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) (z : ambientDomain) :
    branchChart lo hi hlen z = ambientMap z := by
  simp only [branchChart, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]

/-- One angle branch contains the complete positive arc, including its ends. -/
def positiveChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  branchChart (-Real.pi/4) (5*Real.pi/4) (by linarith [Real.pi_pos])

/-- A second angle branch contains the complete negative arc, including its ends. -/
def negativeChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  branchChart (-5*Real.pi/4) (Real.pi/4) (by linarith [Real.pi_pos])

theorem axisPoint_mem_positiveChart {q : ℝ} (hq : q ∈ Icc 0 Real.pi) :
    axisPoint q ∈ positiveChart.source := by
  change q ∈ Ioo (-Real.pi/4) (5*Real.pi/4) ∧
    (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧ (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2)
  rcases hq with ⟨hq0,hqπ⟩
  simp only [mem_Ioo]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

theorem axisPoint_mem_negativeChart {q : ℝ} (hq : q ∈ Icc (-Real.pi) 0) :
    axisPoint q ∈ negativeChart.source := by
  change q ∈ Ioo (-5*Real.pi/4) (Real.pi/4) ∧
    (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧ (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2)
  rcases hq with ⟨hqπ,hq0⟩
  simp only [mem_Ioo]
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- The constructed chart inverse actually recovers every source point. -/
theorem branchChart_left_inverse (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    {z : ambientDomain} (hz : z ∈ branchSet lo hi) :
    (branchChart lo hi hlen).symm (ambientMap z) = z :=
  (branchChart lo hi hlen).left_inv hz

/-- Every point of the actual target has the displayed preimage under the smooth inverse. -/
theorem branchChart_right_inverse (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    {p : TrineProduct} (hp : p ∈ ambientMap '' branchSet lo hi) :
    ambientMap ((branchChart lo hi hlen).symm p) = p :=
  (branchChart lo hi hlen).right_inv hp

end JainFirst.Pairwise.TrineAmbient
