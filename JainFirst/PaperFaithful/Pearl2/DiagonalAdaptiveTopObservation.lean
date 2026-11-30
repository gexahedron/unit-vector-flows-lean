module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteBreak
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase

/-! The topology of the actual normalized top carrier is its real phase topology. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryMorseBoundary FirstUnaryStrings HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

/-- The physical closed-disc map, both ordered marks and the two compact-open ray maps. -/
abbrev TopNativeObservation := C(closedDisc, TrineProduct) × discBoundary × discBoundary ×
  C(Iic (0 : ℝ), TrineLevel) × C(Ici (0 : ℝ), TrineLevel)

def topObservation (i : Fin 3) (s : TopPhaseFibre i) : TopNativeObservation :=
  let u := topMarkedRepresentative i s.val
  let a := upperOrbit i s.val
  ⟨u.map.val.closedMap, u.mark 0, u.mark 1, AdaptiveMinimum.adaptiveRay (Iic 0) (a.eval 0),
    AdaptiveMinimum.adaptiveRay (Ici 0) (a.eval 1)⟩

private def sourceCoordinate (a : TopNativeObservation) : ℝ :=
  ((a.2.1 : ℂ).im) / (1 - (a.2.1 : ℂ).re)

private theorem sourceCoordinate_topObservation (i : Fin 3) (s : TopPhaseFibre i) :
    sourceCoordinate (topObservation i s) = s.val := by
  unfold topObservation sourceCoordinate
  dsimp only
  rw [topMark_zero]
  exact phase_parameter_recover s.val

private theorem continuous_topObservation (i : Fin 3) : Continuous (topObservation i) := by
  have h₀ : Continuous (fun s : TopPhaseFibre i ↦ (topMarkedRepresentative i s.val).mark 0) := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.comp (continuous_topSourcePhase.comp continuous_subtype_val)).congr
      (fun s ↦ (topMark_zero i s.val).symm)
  have h₁ : Continuous (fun s : TopPhaseFibre i ↦ (topMarkedRepresentative i s.val).mark 1) := by
    refine (continuous_const (y := triangleFirstMark)).congr fun s ↦ ?_
    apply Subtype.ext
    exact firstMark_value.trans (topMark_one i s.val).symm
  have ho : Continuous (fun s : TopPhaseFibre i ↦
      AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i s.val).eval 0)) :=
    (AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ))).continuous.comp
      ((continuous_upperOrbit_output i).comp continuous_subtype_val)
  have hi : Continuous (fun s : TopPhaseFibre i ↦
      AdaptiveMinimum.adaptiveRay (Ici (0 : ℝ)) ((upperOrbit i s.val).eval 1)) := by
    exact continuous_const.congr (fun s ↦ congrArg _ (upperOrbit_exterior i s.val).symm)
  have hmap : Continuous (fun s : TopPhaseFibre i ↦ (topMarkedRepresentative i s.val).map.val.closedMap) :=
    continuous_const (y := (topCollisionDisc i).map.val.closedMap)
  exact hmap.prodMk (h₀.prodMk (h₁.prodMk (ho.prodMk hi)))

private theorem sourceCoordinate_continuous_on_range (i : Fin 3) :
    Continuous (fun a : range (topObservation i) ↦ sourceCoordinate a.val) := by
  let q (a : range (topObservation i)) : ℂ := a.val.2.1
  have hc : Continuous q := continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_subtype_val : Continuous (Subtype.val : range (topObservation i) → TopNativeObservation))))
  have hne (a : range (topObservation i)) : 1 - (q a).re ≠ 0 := by
    obtain ⟨s, hs⟩ := a.property
    change 1 - ((a.val.2.1 : ℂ).re) ≠ 0
    rw [← hs]
    change 1 - (((topMarkedRepresentative i s.val).mark 0 : ℂ).re) ≠ 0
    rw [topMark_zero]
    change 1 - (s.val ^ 2 - 1) / (s.val ^ 2 + 1) ≠ 0
    intro he
    have hd : (s.val ^ 2 - 1) / (s.val ^ 2 + 1) = 1 := by linarith only [he]
    have hh := (div_eq_iff (phaseDen_pos s.val).ne').1 hd
    linarith only [hh]
  exact (Complex.continuous_im.comp hc).div (continuous_const.sub (Complex.continuous_re.comp hc)) hne

/-- Recovering the real phase from the actual ordered source mark is continuous.
The normalized observations therefore carry the full interior topology. -/
def topObservationHomeomorph (i : Fin 3) : TopPhaseFibre i ≃ₜ range (topObservation i) := by
  have hinj : Injective (topObservation i) := by
    intro a b h
    apply Subtype.ext
    have he := congrArg sourceCoordinate h
    rwa [sourceCoordinate_topObservation, sourceCoordinate_topObservation] at he
  let e := Equiv.ofInjective (topObservation i) hinj
  refine ⟨e, (continuous_topObservation i).subtype_mk _, ?_⟩
  apply continuous_induced_rng.2
  refine (sourceCoordinate_continuous_on_range i).congr fun a ↦ ?_
  have ha : topObservation i (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  exact (congrArg sourceCoordinate ha).symm.trans (sourceCoordinate_topObservation i (e.symm a))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
