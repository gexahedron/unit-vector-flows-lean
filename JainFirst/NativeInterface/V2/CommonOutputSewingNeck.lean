module

public import JainFirst.NativeInterface.V2.CommonOutputSewing
public import JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.Floer.UnaryStripTransport

/-! The actual normalized second-input gauges use the common output neck. -/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- Removing the common parent normalization gives exactly the shared affine
neck gauge, on the whole closed disc. -/
theorem secondInputRelativeGauge_matches_neckGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    EqOn ((secondInputRootGauge r hr hr').invFun ∘ (secondInputChildGauge r hr hr').toFun)
      (oneNodeSecondNeckGauge (secondInputDilation r hr) (secondInputDilation_pos r hr)).toFun
      closedDisc := by
  intro z hz
  rw [Function.comp_apply, relative_eq_raw r hr hr' hz]
  let s := secondInputDilation r hr
  have hs : 0 < s := secondInputDilation_pos r hr
  by_cases h1 : z = 1
  · subst z
    change (affine r hr).gauge.toFun ((outputFrame normalizedTriangle).toFun 1) =
      (translateDisc separation).toFun ((oneNodeChildGauge s hs).toFun 1)
    rw [triangle_outputFrame_toFun, BoundaryAffine.gauge_one, childGauge_one, translateDisc_one]
  · have hw := inverseCayley_im_nonneg hz h1
    have h := rawChildGauge_cayley r hr hw
    rw [cayley_inverseCayley h1] at h
    rw [h]
    change cayley ((b : ℂ) + (s : ℂ) * (inverseCayley z - a)) =
      (translateDisc separation).toFun ((oneNodeChildGauge s hs).toFun z)
    rw [childGauge_apply s hs hz h1,
      translateDisc_toCayley separation (affine_im_nonneg a hs.le hw)]
    congr 1
    unfold separation
    push_cast
    ring

/-- The full actual normalized gauge pullback carries the same nodal
Hamiltonian one-form, including its boundary values. -/
theorem secondInputRelativeGauge_neckForm {M : Type} (H : ℝ × M → ℝ)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) (v : ℂ) (x : M) :
    let R := secondInputRootGauge r hr hr'
    let C := secondInputChildGauge r hr hr'
    oneNodeSecondNeckForm H (R.invFun (C.toFun z))
      (fderivWithin ℝ R.invFun closedDisc (C.toFun z)
        (fderivWithin ℝ C.toFun closedDisc z v)) x =
      oneNodeNeckForm H z v x := by
  dsimp only
  let R := secondInputRootGauge r hr hr'
  let C := secondInputChildGauge r hr hr'
  let f := oneNodeSecondNeckGauge (secondInputDilation r hr) (secondInputDilation_pos r hr)
  have h : EqOn (R.invFun ∘ C.toFun) f.toFun closedDisc :=
    secondInputRelativeGauge_matches_neckGauge r hr hr'
  have he : R.invFun (C.toFun z) = f.toFun z := h hz.1
  have hc := C.fderivWithin_closedDisc_comp R.symm hz.1
  change fderivWithin ℝ (R.invFun ∘ C.toFun) closedDisc z =
    (fderivWithin ℝ R.invFun closedDisc (C.toFun z)).comp (fderivWithin ℝ C.toFun closedDisc z) at hc
  rw [fderivWithin_congr' h hz.1] at hc
  have hd := congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D v) hc
  change fderivWithin ℝ f.toFun closedDisc z v =
    fderivWithin ℝ R.invFun closedDisc (C.toFun z) (fderivWithin ℝ C.toFun closedDisc z v) at hd
  change oneNodeSecondNeckForm H (R.invFun (C.toFun z))
    (fderivWithin ℝ R.invFun closedDisc (C.toFun z)
      (fderivWithin ℝ C.toFun closedDisc z v)) x = _
  rw [he, ← hd]
  exact oneNodeSecondNeckForm_crossGauge H _ _ hz v x

end JainFirst.NativeInterface.V2.CommonOutputSewing
