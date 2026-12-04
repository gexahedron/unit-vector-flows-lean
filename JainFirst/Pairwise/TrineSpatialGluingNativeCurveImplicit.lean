module

public import TauCeti.Analysis.Fredholm.LevelSet.Smooth
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import all TauCeti.Analysis.Fredholm.LevelSet.Smooth
import all TauCeti.Analysis.Fredholm.LevelSet.Basic
import all TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import all Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Real coordinates on a regular one-dimensional Banach zero set

The coordinate chart is obtained from the complemented-kernel implicit
function theorem. Its inverse is smooth on its whole open target after
restriction to the equation's smooth region and the invertibility
neighbourhood of the implicit coordinates. At the origin its derivative
identifies the real line with the kernel of the original derivative.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {W Y : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A real coordinate on the actual zero set, together with the smooth
inverse in its original Banach space and its full tangent-kernel identity. -/
structure ImplicitCurveData (f : W → Y) (L : W →L[ℝ] Y) (a : W)
    (ha : f a = 0) (U : Set W) where
  chart : OpenPartialHomeomorph {x : W // f x = 0} ℝ
  center_mem : (⟨a, ha⟩ : {x : W // f x = 0}) ∈ chart.source
  center_zero : chart ⟨a, ha⟩ = 0
  source_subset : ∀ z ∈ chart.source, z.val ∈ U
  inverse_smooth : ContDiffOn ℝ ∞ (fun t ↦ (chart.symm t).val) chart.target
  tangent : ℝ →L[ℝ] W
  tangent_injective : Injective tangent
  tangent_range : tangent.range = L.ker
  inverse_derivative : HasFDerivAt (fun t ↦ (chart.symm t).val) tangent 0

/-- Surjectivity and a one-dimensional Fredholm kernel produce real
coordinates, rather than merely a dimension count. -/
theorem exists_implicitCurveData [CompleteSpace W] [CompleteSpace Y]
    (f : W → Y) (L : W →L[ℝ] Y) (a : W) (ha : f a = 0)
    (U : Set W) (hU : IsOpen U) (haU : a ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hD : HasFDerivAt f L a)
    (hFred : L.IsFredholm) (hSurj : Surjective L)
    (hDim : Module.finrank ℝ L.ker = 1) :
    Nonempty (ImplicitCurveData f L a ha U) := by
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hU.mem_nhds haU)
  have hs : HasStrictFDerivAt f L a := hfa.hasStrictFDerivAt hD (by simp)
  have hOn : L.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let hk := hFred.closedComplemented_ker
  let : FiniteDimensional ℝ L.ker := hFred.finite_ker
  let K : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hDim)
  let e := levelSetChart hs hOn hk ha
  let V := U ∩ hs.implicitCoordSource hOn hk
  have hV : IsOpen V := hU.inter (hs.isOpen_implicitCoordSource hOn hk)
  let e₀ := e.restrOpen (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val)
  let c := e₀.trans K.toHomeomorph.toOpenPartialHomeomorph
  have hea : (⟨a, ha⟩ : {x : W // f x = 0}) ∈ e.source :=
    mem_levelSetChart_source hs hOn hk ha
  have he₀a : (⟨a, ha⟩ : {x : W // f x = 0}) ∈ e₀.source :=
    ⟨hea, haU, hs.mem_implicitCoordSource hOn hk⟩
  have hca : (⟨a, ha⟩ : {x : W // f x = 0}) ∈ c.source :=
    ⟨he₀a, Set.mem_univ _⟩
  have hcz : c ⟨a, ha⟩ = 0 := by
    change K (e ⟨a, ha⟩) = 0
    rw [levelSetChart_apply_self]
    exact K.map_zero
  have hct (t : ℝ) (ht : t ∈ c.target) : K.symm t ∈ e₀.target := ht.2
  have hsmooth : ContDiffOn ℝ ∞ (fun t ↦ (c.symm t).val) c.target := by
    intro t ht
    have hkt := hct t ht
    have hx := e₀.map_target hkt
    have hke : K.symm t ∈ e.target := hkt.1
    have hi := contDiffAt_coe_levelSetChart_symm_of_mem hs hOn hk ha hke hx.2.2
      (hf.contDiffAt (hU.mem_nhds hx.2.1))
    have hiK := hi.comp t K.symm.contDiff.contDiffAt
    exact hiK.contDiffWithinAt
  let T : ℝ →L[ℝ] W := L.ker.subtypeL.comp (K.symm : ℝ →L[ℝ] L.ker)
  have hTi : Injective T := fun x y h ↦ K.symm.injective (Subtype.ext h)
  have hTr : T.range = L.ker := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact (K.symm t).property
    · intro hw
      refine ⟨K ⟨w, hw⟩, ?_⟩
      change (K.symm (K ⟨w, hw⟩)).val = w
      rw [K.symm_apply_apply]
  have hd := (hasStrictFDerivAt_coe_levelSetChart_symm hs hOn hk ha).hasFDerivAt
  have hdK : HasFDerivAt (fun t ↦ (c.symm t).val) T 0 := by
    have hd₀ : HasFDerivAt (fun k ↦ (e.symm k).val) L.ker.subtypeL (K.symm 0) := by
      simpa only [map_zero] using hd
    exact hd₀.comp 0 K.symm.hasFDerivAt
  exact ⟨{
    chart := c
    center_mem := hca
    center_zero := hcz
    source_subset := fun _ hz ↦ hz.1.2.1
    inverse_smooth := hsmooth
    tangent := T
    tangent_injective := hTi
    tangent_range := hTr
    inverse_derivative := hdK }⟩

end JainFirst.Pairwise.TrineAmbient.GluingNativeCurve
