module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.Strip

/-!
# Comparison of actual product-sphere strip frames

At a common point of two compactified strips, their product-rotation frames give
an exact change of model fibre. It preserves the round complex structure and the
symplectic form. In compatible Euclidean coordinates it is therefore an actual
unitary matrix. The two endpoint comparisons extend to a smooth axial unitary
gauge with constant tails.
-/

public noncomputable section

open Function Manifold Matrix TauCeti
open scoped ContDiff Manifold Matrix.Norms.Elementwise

namespace JainFirst.Floer.V4.StripProductTransport

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

variable {u v : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

/-- The literal change from the first rotation frame to the second. Its geometric
identification is used only when the two represented points agree. -/
def modelComparison (T : StripProductTransport u) (S : StripProductTransport v)
    (q r : Square) : Fibre ≃L[ℝ] Fibre :=
  (T.tangentFromModel q).trans
    ((tangentSpaceCast (sphereProductModel D) (u q) (v r)).trans (S.tangentFromModel r).symm)

/-- The comparison is the actual composition of the two tangent frames. -/
theorem tangentFromModel_modelComparison (q r : Square) (x : Fibre) :
    (S.tangentFromModel r (modelComparison T S q r x) : Fibre) =
      (T.tangentFromModel q x : Fibre) :=
  (S.tangentFromModel r).apply_symm_apply _

/-- Equality of the actual rotation matrices gives equality of the model
tangent frames, including at the compactified strip ends. -/
theorem tangentFromModel_eq_of_matrixMap_eq {q r : Square}
    (h : T.matrixMap q = T.matrixMap r) (x : Fibre) :
    (T.tangentFromModel q x : Fibre) = (T.tangentFromModel r x : Fibre) := by
  have hR : T.rotations q = T.rotations r := by
    funext d
    apply Subtype.ext
    exact congrFun h d
  rw [tangentFromModel_apply, tangentFromModel_apply]
  change (mfderiv (sphereProductModel D) (sphereProductModel D)
      (TiltedTorus.productRotation (T.rotations q))
      (u (stripTransportMidpoint, stripTransportMidpoint))
      ((tangentSpaceCastModel (sphereProductModel D)
        (u (stripTransportMidpoint, stripTransportMidpoint))).symm x) : Fibre) = _
  rw [hR]
  rfl

/-- In a common chart at the same physical point, the exact product-frame
comparison maps the first inverse chart frame to the second. -/
theorem modelComparison_chartInverse
    (ψ : PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, Fibre)
      (D → UnitSphere) Fibre ∞)
    {q r : Square} (hp : u q = v r) (hq : u q ∈ ψ.source) (hr : v r ∈ ψ.source)
    (x : Fibre) :
    modelComparison T S q r
        (((T.tangentFromModel q).trans (partialChartFrame ψ (u q) hq)).symm x) =
      ((S.tangentFromModel r).trans (partialChartFrame ψ (v r) hr)).symm x := by
  apply (S.tangentFromModel r).injective
  rw [tangentFromModel_modelComparison]
  change T.tangentFromModel q ((T.tangentFromModel q).symm
      ((partialChartFrame ψ (u q) hq).symm x)) =
    S.tangentFromModel r ((S.tangentFromModel r).symm
      ((partialChartFrame ψ (v r) hr).symm x))
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  congr 1
  exact proof_irrel_heq hq hr

/-- At a common physical point the exact frame change intertwines the two
constant round model structures. -/
theorem modelComparison_intertwines {q r : Square} (hp : u q = v r) (x : Fibre) :
    modelComparison T S q r (modelStructure (u := u) x) =
      modelStructure (u := v) (modelComparison T S q r x) := by
  apply (S.tangentFromModel r).injective
  rw [tangentFromModel_modelComparison, tangentFromModel_intertwines S r,
    tangentFromModel_modelComparison]
  have h := tangentFromModel_intertwines T q x
  have hPoint := congrArg (fun p : D → UnitSphere ↦
    ((potentialProductStructure D).toEndomorphism p (show Fibre from T.tangentFromModel q x) : Fibre)) hp
  exact h.trans hPoint

/-- At a common physical point the exact frame change preserves the two actual
model symplectic forms. -/
theorem modelComparison_symplectic {q r : Square} (hp : u q = v r) (x y : Fibre) :
    modelSymplecticForm v (modelComparison T S q r x) (modelComparison T S q r y) =
      modelSymplecticForm u x y := by
  rw [← tangentFromModel_eval₂ v S r, tangentFromModel_modelComparison,
    tangentFromModel_modelComparison]
  have h := tangentFromModel_eval₂ u T q x y
  have hPoint := congrArg (fun p : D → UnitSphere ↦ (sphereProductForm D).eval₂ p
    (show Fibre from T.tangentFromModel q x) (show Fibre from T.tangentFromModel q y)) hp
  exact hPoint.symm.trans h

/-- Compatible Euclidean coordinates turn the actual common-point comparison
of sphere-product strip frames into a unitary matrix. -/
theorem exists_unitary_modelComparison {n : ℕ}
    (e : Fibre ≃L[ℝ] H n) (f : Fibre ≃L[ℝ] H n)
    (heJ : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)
    (hfJ : ∀ x, f (modelStructure (u := v) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm u x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = modelSymplecticForm v x y)
    {q r : Square} (hp : u q = v r) :
    ∃ C : U n, ∀ x : Fibre,
      Matrix.UnitaryGroup.toLinearIsometryEquiv C (e x) = f (modelComparison T S q r x) := by
  let g : H n ≃L[ℝ] H n := e.symm.trans ((modelComparison T S q r).trans f)
  have heInv (x : H n) : e.symm (Complex.I • x) = modelStructure (u := u) (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, heJ, e.apply_symm_apply]
  have hJ (x : H n) : g (Complex.I • x) = Complex.I • g x := by
    change f (modelComparison T S q r (e.symm (Complex.I • x))) =
      Complex.I • f (modelComparison T S q r (e.symm x))
    rw [heInv, modelComparison_intertwines T S hp, hfJ]
  have hω (x y : H n) : (inner ℂ (g x) (g y)).im = (inner ℂ x y).im := by
    change (inner ℂ (f (modelComparison T S q r (e.symm x)))
      (f (modelComparison T S q r (e.symm y)))).im = _
    rw [hfω, modelComparison_symplectic T S hp, ← heω, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨C, hC⟩ := exists_stripUnitary_of_complex_symplectic_equiv g hJ hω
  refine ⟨C, fun x ↦ ?_⟩
  rw [hC]
  change f (modelComparison T S q r (e.symm (e x))) = _
  rw [e.symm_apply_apply]

/-- The actual two endpoint comparisons extend to one smooth unitary gauge.
Only equality of the represented endpoint points is required. -/
theorem exists_smooth_unitary_commonEndTransport {n : ℕ}
    (e : Fibre ≃L[ℝ] H n) (f : Fibre ≃L[ℝ] H n)
    (heJ : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)
    (hfJ : ∀ x, f (modelStructure (u := v) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm u x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = modelSymplecticForm v x y)
    (q r : Bool → Square) (hp : ∀ d, u (q d) = v (r d)) :
    ∃ C : ℝ → U n,
      ContDiff ℝ ∞ (fun s ↦ (C s : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ (d : Bool) s, (if d then 1 ≤ s else s ≤ -1) → ∀ x : Fibre,
        Matrix.UnitaryGroup.toLinearIsometryEquiv (C s) (e x) =
          f (modelComparison T S (q d) (r d) x) := by
  classical
  choose W hW using fun d ↦ exists_unitary_modelComparison T S e f heJ hfJ heω hfω (hp d)
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (W false) (W true)
  refine ⟨C, hC, fun d s hs x ↦ ?_⟩
  cases d
  · rw [hCL s hs]
    exact hW false x
  · rw [hCR s hs]
    exact hW true x

end JainFirst.Floer.V4.StripProductTransport

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "L" Z:max => V2.decoratedLabels G Z
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "edge" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

variable {pair : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
  {input output : HamiltonianChord (I := sphereProductModel (Dart E)) pair
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u v : Strip pair input output)

local notation "w₁" => heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
local notation "w₂" => heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y v)

/-- Two actual strips with the same chords have the same straightened map on
both compactified ends. -/
theorem heightGraphStripStraightenedMap_commonEnd (d : Bool) (t : ChordInterval) :
    w₁ (edge d, t) = w₂ (edge d, t) := by
  rw [heightGraphStripStraightenedMap_apply, heightGraphStripStraightenedMap_apply]
  let A := roundGraphHeightPairData G φ X Y
  change chordFlow A (t : ℝ) 0 (u.map (edge d, t)) =
    chordFlow A (t : ℝ) 0 (v.map (edge d, t))
  cases d
  · change chordFlow A (t : ℝ) 0 (u.map (chordStart, t)) =
      chordFlow A (t : ℝ) 0 (v.map (chordStart, t))
    rw [u.atOutput, v.atOutput]
  · change chordFlow A (t : ℝ) 0 (u.map (chordFinish, t)) =
      chordFlow A (t : ℝ) 0 (v.map (chordFinish, t))
    rw [u.atInput, v.atInput]

/-- The endpoint change between the actual product frames of two native strips
with the same chords extends to a smooth unitary gauge with constant tails. -/
theorem exists_roundGraph_commonEndUnitaryGauge {n : ℕ}
    (T : StripProductTransport w₁) (S : StripProductTransport w₂)
    (e : Fibre ≃L[ℝ] H n) (f : Fibre ≃L[ℝ] H n)
    (heJ : ∀ x, e (StripProductTransport.modelStructure (u := w₁) x) = Complex.I • e x)
    (hfJ : ∀ x, f (StripProductTransport.modelStructure (u := w₂) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w₁ x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = StripProductTransport.modelSymplecticForm w₂ x y) :
    ∃ C : ℝ → U n,
      ContDiff ℝ ∞ (fun s ↦ (C s : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ (d : Bool) s, (if d then 1 ≤ s else s ≤ -1) → ∀ x : Fibre,
        Matrix.UnitaryGroup.toLinearIsometryEquiv (C s) (e x) =
          f (StripProductTransport.modelComparison T S
            (edge d, stripTransportMidpoint) (edge d, stripTransportMidpoint) x) :=
  StripProductTransport.exists_smooth_unitary_commonEndTransport T S e f heJ hfJ heω hfω
    (fun d ↦ (edge d, stripTransportMidpoint)) (fun d ↦ (edge d, stripTransportMidpoint))
    (fun d ↦ heightGraphStripStraightenedMap_commonEnd G φ u v d stripTransportMidpoint)

end JainFirst.Floer.V4
