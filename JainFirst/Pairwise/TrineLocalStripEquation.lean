module

public import JainFirst.Pairwise.TrineLocalStripLift
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The balanced equation for actual native strips with the prescribed local
coefficients. The only differential argument is the ordinary chain rule and
injectivity of the already constructed coordinate derivative. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- The native derivative of either complete circle chart is injective. -/
theorem circleMap_derivative_injective (other : Bool) (z : ambientDomain) :
    Function.Injective (mfderiv IS I₃ (circleMap other) z) := by
  intro v w hvw
  apply sub_eq_zero.mp
  apply area_separatingLeft
  intro u
  rw [← circleMap_area other z (v-w) u, map_sub, hvw, sub_self]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- Ordinary coordinates of the finite part of a compactified lift. -/
def liftCoordinates (v : C(Square,ambientDomain)) (z : ℝ × ℝ) : Space :=
  (stripMap v z).val

/-- The native derivative of an open Euclidean lift is its ordinary derivative. -/
theorem liftCoordinates_derivative (v : C(Square,ambientDomain)) (z w : ℝ × ℝ) :
    mfderiv IP IS (stripMap v) z w = fderiv ℝ (liftCoordinates v) z w := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply (f := stripMap v), mfderiv_eq_fderiv]
  rfl

/-- Native smoothness of the lift gives ordinary smooth coordinate functions. -/
theorem liftCoordinates_smooth (v : C(Square,ambientDomain))
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip) :
    ContDiffOn ℝ ∞ (liftCoordinates v) closedStrip :=
  (contMDiff_subtype_val.comp_contMDiffOn hs).contDiffOn

/-- The six scalar equations of the complete balanced local model. -/
theorem balanced_residual_iff (ε : ℝ) (z a b : Space) :
    a+fullLinearJ (b-balancedVector ε z)=0 ↔
      a.1.1-b.1.2=ε*Real.sin z.1.1*Real.cos z.1.2 ∧
      a.1.2+b.1.1=ε*Real.cos z.1.1*Real.sin z.1.2 ∧
      a.2.1.1-b.2.1.2=0 ∧ a.2.1.2+b.2.1.1=0 ∧
      a.2.2.1-b.2.2.2=0 ∧ a.2.2.2+b.2.2.1=0 := by
  simp only [fullLinearJ_apply, balancedVector, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
    sub_zero]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩⟩
    exact ⟨by linarith,by linarith,by linarith,h₄,by linarith,h₆⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨⟨by linarith,h₄⟩,⟨by linarith,h₆⟩⟩⟩

/-- The balanced equation expresses the energy density as the six squares
of the horizontal derivatives. -/
theorem balanced_area_eq_sum_squares (a b : Space) (h : a+fullLinearJ b=0) :
    area a b = a.1.1^2+a.1.2^2+a.2.1.1^2+a.2.1.2^2+a.2.2.1^2+a.2.2.2^2 := by
  have hj := congrArg (fun w : Space ↦ fullLinearJ w) h
  simp only [AlmostComplexStructure.apply_add,AlmostComplexStructure.apply_apply,
    AlmostComplexStructure.apply_zero] at hj
  have hb : b=fullLinearJ a := (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hj)).symm
  rw [hb]
  simp only [area,fullLinearJ_apply]
  ring

/-- The chain rule for an actual lifted compactified map. -/
theorem liftedStrip_derivative
    (other : Bool) (u : C(Square,TrineProduct)) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (w : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap u) z w =
      mfderiv IS I₃ (circleMap other) (stripMap v z)
        (fderiv ℝ (liftCoordinates v) z w) := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd := ((hs.mono (fun _ h ↦ Ioo_subset_Icc_self h)).mdifferentiableOn
    (by simp)).mdifferentiableAt (ho.mem_nhds hz)
  have he : circleMap other ∘ stripMap v=stripMap u := funext fun a ↦ hv _
  rw [← he, mfderiv_comp_apply z ((contMDiff_circleMap other).mdifferentiableAt
    (by simp)) hd, liftCoordinates_derivative]

/-- Any native datum with the displayed Hamiltonian and prescribed structure
along the strip gives the actual balanced equation in the constructed lift. -/
theorem nativeLift_balanced_equation
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    fderiv ℝ (liftCoordinates v) z (1,0) +
      fullLinearJ (fderiv ℝ (liftCoordinates v) z (0,1) -
        balancedVector ε (liftCoordinates v z)) = 0 := by
  have he := u.equation z hz
  rw [stripTimeDerivative] at he
  rw [hJ z hz] at he
  simp only [hH] at he
  rw [liftedStrip_derivative other u.map v hv hs hz (1,0),
    liftedStrip_derivative other u.map v hv hs hz (0,1)] at he
  have hm : circleMap other (stripMap v z)=stripMap u.map z := hv _
  rw [← hm] at he
  have hh := localModelTube_height (hU (stripParameter z.1,chordParameter z.2))
  have ht := localModelTube_subset_globalTube (hU (stripParameter z.1,chordParameter z.2))
  rw [globalHamiltonian_circleMap_vectorField other ε (stripMap v z) hh, ← map_sub] at he
  have hj := globalStructure_circleMap_transport other (stripMap v z) ht
    (fderiv ℝ (liftCoordinates v) z (0,1)-balancedVector ε (stripMap v z).val)
  apply circleMap_derivative_injective other (stripMap v z)
  rw [map_zero]
  calc
    _ = mfderiv IS I₃ (circleMap other) (stripMap v z)
          (fderiv ℝ (liftCoordinates v) z (1,0)) +
        mfderiv IS I₃ (circleMap other) (stripMap v z)
          (fullLinearJ (fderiv ℝ (liftCoordinates v) z (0,1)-
            balancedVector ε (stripMap v z).val)) := map_add _ _ _
    _ = _ := congrArg (fun w ↦ mfderiv IS I₃ (circleMap other) (stripMap v z)
      (fderiv ℝ (liftCoordinates v) z (1,0)) + w) hj.symm
    _ = 0 := he

/-- The actual native area density becomes the balanced coordinate density. -/
theorem nativeLift_balanced_density
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (other : Bool) (u : C(Square,TrineProduct)) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity D u z =
      area (fderiv ℝ (liftCoordinates v) z (1,0))
        (fderiv ℝ (liftCoordinates v) z (0,1)-balancedVector ε (liftCoordinates v z)) := by
  unfold stripDensity stripTimeDerivative
  simp only [hH]
  rw [liftedStrip_derivative other u v hv hs hz (1,0),
    liftedStrip_derivative other u v hv hs hz (0,1)]
  have hm : circleMap other (stripMap v z)=stripMap u z := hv _
  rw [← hm, globalHamiltonian_circleMap_vectorField other ε (stripMap v z)
    (localModelTube_height (hU _)), ← map_sub]
  exact circleMap_area other (stripMap v z) _ _

end JainFirst.Pairwise.TrineAmbient
