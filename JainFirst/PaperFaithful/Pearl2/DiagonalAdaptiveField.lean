module

public import JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates

/-!
# The specified smooth projective vector field

The time derivative at zero uses the exponential action with the rates
read at the actual base point. The rates can then vary along its integral
curves.
-/

public noncomputable section

open Function Matrix Projectivization Set TauCeti Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀

private def rateLinearMap (g : Fin 4 → ℝ) (t : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun v k := Real.exp (-g k * t) * v k
  map_add' v w := by
    ext k
    simp [mul_add]
  map_smul' a v := by
    ext k
    simp
    ring

private theorem rateLinearMap_injective (g : Fin 4 → ℝ) (t : ℝ) :
    Injective (rateLinearMap g t) := by
  intro v w h
  ext k
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (congrFun h k)

def frozenRateAction (t : ℝ) (q : ProjectiveTrine) : ProjectiveTrine :=
  Projectivization.map (rateLinearMap (projectiveRate q) t)
    (rateLinearMap_injective (projectiveRate q) t) q

private theorem frozenRateAction_mk (t : ℝ) (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    frozenRateAction t (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (rateLinearMap (projectiveRate (Projectivization.mk ℝ v hv)) t v)
        (by
          intro h
          exact hv ((rateLinearMap_injective _ t) (h.trans (map_zero _).symm))) :=
  Projectivization.map_mk _ _ _ _

private theorem frozenRateAction_affineOpen (k : Fin 4) (t : ℝ) (q : ProjectiveTrine) :
    frozenRateAction t q ∈ affineOpen k ↔ q ∈ affineOpen k := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [frozenRateAction_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff]
    change Real.exp (-projectiveRate (Projectivization.mk ℝ v hv) k * t) * v k ≠ 0 ↔ v k ≠ 0
    exact ⟨fun h hz ↦ h (by simp [hz]), fun h ↦ mul_ne_zero (Real.exp_ne_zero _) h⟩

theorem frozenRateAction_chart (k : Fin 4) (t : ℝ) (q : ProjectiveTrine) (j : Fin 3) :
    affineChart k (frozenRateAction t q) j =
      Real.exp ((projectiveRate q k - projectiveRate q (k.succAbove j)) * t) *
        affineChart k q j := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [frozenRateAction_mk, affineChart_mk, affineChart_mk]
    let g := projectiveRate (Projectivization.mk ℝ v hv)
    change (Real.exp (-g (k.succAbove j) * t) * v (k.succAbove j)) /
      (Real.exp (-g k * t) * v k) =
        Real.exp ((g k - g (k.succAbove j)) * t) * (v (k.succAbove j) / v k)
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    ring

theorem frozenRateAction_zero (q : ProjectiveTrine) : frozenRateAction 0 q = q := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [frozenRateAction_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext k
    simp [rateLinearMap]

theorem frozenRateAction_contMDiff : ContMDiff 𝕋 𝕀 ∞ (uncurry frozenRateAction) := by
  intro a
  obtain ⟨k, hk⟩ := exists_mem_affineOpen a.2
  have hchart : ContMDiffAt 𝕀 𝕀 ∞ (affineChart (K := ℝ) k) a.2 :=
    (contMDiffOn_affineChart k ∞).contMDiffAt ((isOpen_affineOpen k).mem_nhds hk)
  let χ (p : ℝ × ProjectiveTrine) : Fin 3 → ℝ :=
    fun j ↦ Real.exp ((projectiveRate p.2 k - projectiveRate p.2 (k.succAbove j)) * p.1) *
      affineChart k p.2 j
  have hχ : ContMDiffAt 𝕋 𝕀 ∞ χ a := by
    apply contMDiffAt_pi_module_iff.2
    intro j
    have hrate : ContMDiffAt 𝕋 𝓘(ℝ) ∞
        (fun p : ℝ × ProjectiveTrine ↦ projectiveRate p.2 k - projectiveRate p.2 (k.succAbove j)) a :=
      ((projectiveRate_contMDiff k).sub (projectiveRate_contMDiff (k.succAbove j))).contMDiffAt.comp
        a contMDiffAt_snd
    have ht : ContMDiffAt 𝕋 𝓘(ℝ) ∞ (fun p : ℝ × ProjectiveTrine ↦ p.1) a :=
      contMDiffAt_fst
    have he := Real.contDiff_exp.contMDiff.contMDiffAt.comp a (hrate.mul ht)
    have hv : ContMDiffAt 𝕋 𝓘(ℝ) ∞
        (fun p : ℝ × ProjectiveTrine ↦ affineChart k p.2 j) a :=
      (contMDiffAt_pi_module_iff.1 hchart j).comp a contMDiffAt_snd
    exact he.mul hv
  apply ((contMDiff_affineChart_symm k ∞).contMDiffAt.comp a hχ).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually ((isOpen_affineOpen k).mem_nhds hk)] with p hp
  have hQ : frozenRateAction p.1 p.2 ∈ affineOpen k := (frozenRateAction_affineOpen k p.1 p.2).2 hp
  change frozenRateAction p.1 p.2 = (affineChart k).symm (χ p)
  have hc : χ p = affineChart k (frozenRateAction p.1 p.2) :=
    funext fun j ↦ (frozenRateAction_chart k p.1 p.2 j).symm
  rw [hc, (affineChart k).left_inv (by rwa [affineChart_source])]

/-- The explicit vector field with the specified homogeneous rates. -/
def adaptiveField (q : ProjectiveTrine) : TangentSpace 𝕀 q :=
  mfderiv 𝕋 𝕀 (uncurry frozenRateAction) (0, q) ((1 : ℝ), (0 : Fin 3 → ℝ))

set_option maxHeartbeats 6500000 in
theorem adaptiveField_contMDiff :
    ContMDiff 𝕀 (ModelWithCorners.tangent 𝕀) ∞
      (fun q ↦ (⟨q, adaptiveField q⟩ : TangentBundle 𝕀 ProjectiveTrine)) := by
  let atZero (q : ProjectiveTrine) : ℝ × ProjectiveTrine := (0, q)
  have h0 : ContMDiff 𝕀 𝕋 ∞ atZero :=
    contMDiff_const.prodMk contMDiff_id
  let velocity (a : ℝ × ProjectiveTrine) : TangentBundle 𝕀 ProjectiveTrine :=
    ⟨frozenRateAction a.1 a.2, mfderiv 𝕋 𝕀 (uncurry frozenRateAction) a ((1 : ℝ), (0 : Fin 3 → ℝ))⟩
  have hl : ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ velocity :=
    TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero
      (m := ∞) frozenRateAction_contMDiff (by simp)
  have he : (fun q ↦ (⟨q, adaptiveField q⟩ : TangentBundle 𝕀 ProjectiveTrine)) =
      velocity ∘ atZero := by
    funext q
    exact Bundle.TotalSpace.ext (frozenRateAction_zero q).symm HEq.rfl
  rw [he]
  exact hl.comp h0

theorem adaptiveField_eq_time_derivative (q : ProjectiveTrine) :
    adaptiveField q = mfderiv 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 1 := by
  let inc : ℝ → ℝ × ProjectiveTrine := fun t ↦ (t, q)
  have hi : MDifferentiableAt 𝓘(ℝ) 𝕋 inc 0 :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  have hf := frozenRateAction_contMDiff.contMDiffAt (x := (0, q))
  have hm := hf.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hvec : mfderiv 𝓘(ℝ) 𝕋 inc 0 (1 : ℝ) = ((1 : ℝ), (0 : Fin 3 → ℝ)) := by
    rw [show inc = (fun t : ℝ ↦ (id t, (fun _ : ℝ ↦ q) t)) from rfl,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
      mfderiv_id, mfderiv_const]
    change ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (Fin 3 → ℝ))) 1 = _
    rfl
  have hc := mfderiv_comp (x := (0 : ℝ))
    (g := uncurry frozenRateAction) (f := inc) hm hi
  change mfderiv 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 =
    (mfderiv 𝕋 𝕀 (uncurry frozenRateAction) (0, q)).comp (mfderiv 𝓘(ℝ) 𝕋 inc 0) at hc
  have he := congrArg (fun L : ℝ →L[ℝ] (Fin 3 → ℝ) ↦ L 1) hc
  change mfderiv 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 1 =
    mfderiv 𝕋 𝕀 (uncurry frozenRateAction) (0, q) (mfderiv 𝓘(ℝ) 𝕋 inc 0 1) at he
  rw [hvec] at he
  exact he.symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
