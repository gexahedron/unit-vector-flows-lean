module

public import JainFirst.Pairwise.TrineGlobalModuli
public import JainFirst.Pairwise.NativeCoefficientStrips

/-! The global geometric strips have the precise boundary conditions used
by the constructed coefficient evaluation. -/

@[expose] public noncomputable section

open TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights

@[simp] theorem globalTrine_eq_nativeLabels : globalTrine=nativeLabels false := rfl

@[simp] theorem globalEquators_eq_nativeLabels : globalEquators=nativeLabels true := by
  ext p
  simp [globalEquators,nativeLabels,nativeTorus,trineSphereProjection,Fin.forall_fin_succ]

/-- The common chords, with the original retained boundary labels. -/
def labelledGlobalArcChord (other : Bool) (ε : ℝ) (input : Bool) :
    HamiltonianChord (globalData ε) (nativeLabels false) (nativeLabels true) :=
  ⟨(globalArcChord other ε input).val,by
    rw [← globalTrine_eq_nativeLabels]
    exact (globalArcChord other ε input).property.1,by
    rw [← globalEquators_eq_nativeLabels]
    exact (globalArcChord other ε input).property.2.1,
    (globalArcChord other ε input).property.2.2.1,
    (globalArcChord other ε input).property.2.2.2⟩

/-- The actual global strips on the original labelled pair. -/
def labelledGlobalArcStrip (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Strip (globalData ε) (labelledGlobalArcChord other ε true)
      (labelledGlobalArcChord other ε false) where
  map := (globalArcStrip other negative ε hε).map
  atOutput := (globalArcStrip other negative ε hε).atOutput
  atInput := (globalArcStrip other negative ε hε).atInput
  atLower s := by
    rw [← globalTrine_eq_nativeLabels]
    exact (globalArcStrip other negative ε hε).atLower s
  atUpper s := by
    rw [← globalEquators_eq_nativeLabels]
    exact (globalArcStrip other negative ε hε).atUpper s
  smooth := (globalArcStrip other negative ε hε).smooth
  equation := (globalArcStrip other negative ε hε).equation
  finiteEnergy := (globalArcStrip other negative ε hε).finiteEnergy

@[simp] theorem labelledGlobalArcStrip_map (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (labelledGlobalArcStrip other negative ε hε).map=globalArcMap other negative ε hε := rfl

theorem labelledGlobalArcStrip_energy (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (labelledGlobalArcStrip other negative ε hε).energy=2*ε :=
  globalArcStrip_energy other negative ε hε

theorem labelledGlobalArcStrip_nonstationary (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (labelledGlobalArcStrip other negative ε hε).Nonstationary :=
  globalArcStrip_nonstationary other negative ε hε

/-- The coefficient of each displayed strip, evaluated on its actual labelled class. -/
def globalArcWeight {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (other negative : Bool) (ε : ℝ) (hε : 0<ε) : Kˣ :=
  nativeStripWeight lambda (labelledGlobalArcStrip other negative ε hε)

/-- The same coefficient is represented by the actual compactified strip rectangle. -/
theorem globalArcWeight_eq_rectangle {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    globalArcWeight lambda other negative ε hε=
      nativeRectangleWeight lambda (labelledGlobalArcStrip other negative ε hε).prismMap
        (labelledGlobalArcStrip other negative ε hε).prismSides 0 1 :=
  nativeStripWeight_eq_rectangle lambda _

end JainFirst.Pairwise.TrineAmbient
