module

public import JainFirst.Pairwise.OrdinaryStageBaseTubeRadius
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Unconditional.PSS.NarySplitStrips

/-! Assemble the actual nonlinear local trine tubes at their original
radii. The output is the original dart sphere product. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer NativeTorusWeights TrineReindex JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The tube in physical graph coordinates; each dart uses its prescribed
vertex slot, with no change to the original local map. -/
def baseStripTube (r : V → ℝ) (tube : V → ℂ × Z → TrineProduct)
    (q : ℂ × W) (d : Dart E) : UnitSphere :=
  toPi (tube ((e).symm d).1 (q.1, baseTubeLocalFibre G φ r q.2 ((e).symm d).1))
    ((e).symm d).2

theorem baseStripTube_numbered (r : V → ℝ) (tube : V → ℂ × Z → TrineProduct)
    (q : ℂ × W) (v : V) (i : Fin 3) :
    baseStripTube G φ r tube q (e ⟨v,i⟩) =
      toPi (tube v (q.1, baseTubeLocalFibre G φ r q.2 v)) i := by
  simp only [baseStripTube, Equiv.symm_apply_apply]

/-- Joint smoothness on the whole normalized tube, not just at its centre. -/
theorem baseStripTube_contMDiffOn (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (tube : V → ℂ × Z → TrineProduct) (s : Set ℂ)
    (h : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ × Z) I₃ ∞ (tube v)
      {q | q.1 ∈ s ∧ ‖q.2‖ < r v}) :
    ContMDiffOn 𝓘(ℝ, ℂ × W) (sphereProductModel (Dart E)) ∞
      (baseStripTube G φ r tube) {q | q.1 ∈ s ∧ ‖q.2‖ < 1} := by
  refine contMDiffOn_pi_iff.2 fun d ↦ ?_
  let v := ((e).symm d).1
  let i := ((e).symm d).2
  have hm : ContMDiff 𝓘(ℝ, ℂ × W) 𝓘(ℝ, ℂ × Z) ∞
      (fun q : ℂ × W ↦ (q.1, baseTubeLocalFibre G φ r q.2 v)) :=
    ((ContinuousLinearMap.fst ℝ ℂ W).prod
      ((ContinuousLinearMap.proj v).comp ((baseTubeLocalFibre G φ r).comp
        (ContinuousLinearMap.snd ℝ ℂ W)))).contDiff.contMDiff
  have hs : MapsTo (fun q : ℂ × W ↦ (q.1, baseTubeLocalFibre G φ r q.2 v))
      {q | q.1 ∈ s ∧ ‖q.2‖ < 1} {q | q.1 ∈ s ∧ ‖q.2‖ < r v} :=
    fun q hq ↦ ⟨hq.1, ((norm_lt_one_iff_baseTubeLocalFibre G φ r hr q.2).mp hq.2) v⟩
  exact contMDiff_apply.comp_contMDiffOn
    (contMDiff_toPi.comp_contMDiffOn ((h v).comp hm.contMDiffOn hs))

/-- Pointwise tube injectivity retains the entire unit dart ball. -/
theorem baseStripTube_injOn (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (tube : V → ℂ × Z → TrineProduct) (z : ℂ)
    (h : ∀ v, InjOn (fun a ↦ tube v (z,a)) {a | ‖a‖ < r v}) :
    InjOn (fun w ↦ baseStripTube G φ r tube (z,w)) {w | ‖w‖ < 1} := by
  intro w₁ hw₁ w₂ hw₂ he
  apply (baseTubeLocalFibre_bijOn G φ r hr).injOn hw₁ hw₂
  funext v
  apply h v ((norm_lt_one_iff_baseTubeLocalFibre G φ r hr w₁).mp hw₁ v)
    ((norm_lt_one_iff_baseTubeLocalFibre G φ r hr w₂).mp hw₂ v)
  apply Function.LeftInverse.injective (fun y ↦ toTuple_toPi y)
  funext i
  have hi := congrFun he (e ⟨v,i⟩)
  simpa only [baseStripTube_numbered] using hi

local notation "Square" => ChordInterval × ChordInterval

/-- Assemble the actual compactified local maps. Evaluation at an ordinary
strip point commutes with the physical tube when the local maps do. -/
theorem baseStripTube_eq_assembledMap (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (tube : V → ℂ × Z → TrineProduct) (f : V → C(Square, TrineProduct))
    (z : ℝ × ℝ) (w : ℂ) (a : V → Z)
    (h : ∀ v, stripMap (f v) z = tube v (w, a v)) :
    stripMap (assembleMapC e (fun v ↦ piMap (f v))) z =
      baseStripTube G φ r tube (w, baseTubeDartFibre G φ r a) := by
  funext d
  let v := ((e).symm d).1
  let i := ((e).symm d).2
  change toPi (stripMap (f v) z) i =
    toPi (tube v (w, baseTubeLocalFibre G φ r (baseTubeDartFibre G φ r a) v)) i
  rw [h v, baseTubeLocalFibre_dartFibre G φ r hr]

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseStripTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseStripTube

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseStripTube_numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseStripTube_numbered

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseStripTube_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseStripTube_contMDiffOn

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseStripTube_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseStripTube_injOn

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseStripTube_eq_assembledMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseStripTube_eq_assembledMap
