module

public import JainFirst.Pairwise.TrineSpatialGluingReadout
public import JainFirst.Pairwise.TrineSpatialSectionHeightGauge
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.TrineSpatialSectionHeightGauge

/-!
# The actual moving middle frame of the physical chord readout

At a resting height chord, the finite fibre derivative factors through the
original native central frame and the genuine inverse time differential.
Consequently two matching components have a common moving middle frame
after fixed changes of their original fibre coordinates. The time
dependence is retained.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

/-- The derivative of the literal finite coordinate map at a rest point
is the original central frame followed by the true inverse time flow.
The normalized chord chart is the one used by physical pregluing. -/
theorem trineGluingChordReadout_fibreDerivative_at_rest
    (f : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (D : StripData trineProductForm) (ψ : Chart) (a : P) (hx : a ∈ ψ.source)
    (hFrame : partialChartFrame ψ a hx = tangentSpaceCastModel I₃ a)
    (hRest : ∀ t, chordVectorField D t a = 0)
    (q : Square) (ha : f q = a) :
    fiberDerivative (trineGluingChordReadout f D ψ) (trineSpatialFeatures f T q, 0) =
      (trineSpatialInverseFlowEquiv D a q.2).toContinuousLinearMap.comp
        (trineSpatialNativeCenterFrame f T q).toContinuousLinearMap := by
  have hFix : chordFlow D (q.2 : ℝ) 0 a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D isSymplectic_trineProductForm.isNondegenerate).of_le (by simp))
      hRest q.2 0
  let B (x : Fibre) := trineSpatialCompactTube f T (q, x)
  let U := chordFlow D (q.2 : ℝ) 0
  have hB0 : B 0 = a := (trineSpatialCompactTube_zero f T q).trans ha
  have hU : ContMDiff I₃ I₃ ∞ U := by
    change ContMDiff I₃ I₃ ∞ (fun x : P ↦ chordFlow D (q.2 : ℝ) 0 x)
    exact (chordFlow_contMDiff D isSymplectic_trineProductForm.isNondegenerate).comp
      ((contMDiff_const (c := ((q.2 : ℝ), (0 : ℝ)))).prodMk contMDiff_id)
  have hBD : MDifferentiableAt 𝓘(ℝ,Fibre) I₃ B 0 :=
    (contMDiff_trineSpatialCompactTube_fibre f T q).mdifferentiableAt (by simp)
  have hUD : MDifferentiableAt I₃ I₃ U (B 0) := hU.mdifferentiableAt (by simp)
  have hBase : (U ∘ B) 0 = a := by rw [Function.comp_apply, hB0]; exact hFix
  have hPsi : MDifferentiableAt I₃ 𝓘(ℝ,Fibre) ψ ((U ∘ B) 0) := by
    rw [hBase]
    exact ψ.mdifferentiableAt (by simp) hx
  have hDom : (trineSpatialFeatures f T q, (0 : Fibre)) ∈
      trineGluingChordReadoutDomain f D ψ := by
    refine ⟨?_, ?_⟩
    · change trineSpatialResidualAmbient f (trineSpatialFeatures f T q, 0) ∈
        sphereProductAmbientOpen (Fin 3)
      rw [trineSpatialResidualAmbient_eq_compactTube]
      exact trineSpatialInclusion_mem_ambientOpen _
    · change trineGluingChordReadoutPoint f D (trineSpatialFeatures f T q, 0) ∈ ψ.source
      rw [trineGluingChordReadoutPoint_features, trineSpatialCompactTube_zero, ha, hFix]
      exact hx
  have hd := hasFDerivAt_fiberDerivative (trineGluingChordReadout f D ψ)
    (((contDiffOn_trineGluingChordReadout f D ψ _ hDom).contDiffAt
      ((isOpen_trineGluingChordReadoutDomain f D ψ).mem_nhds hDom)).differentiableAt (by simp))
  have hEq : (fun x : Fibre ↦ trineGluingChordReadout f D ψ (trineSpatialFeatures f T q, x)) =
      ψ ∘ (U ∘ B) := by
    funext x
    exact congrArg ψ (trineGluingChordReadoutPoint_features f T D q x)
  rw [hEq] at hd
  have hread : mfderiv 𝓘(ℝ,Fibre) 𝓘(ℝ,Fibre) (ψ ∘ (U ∘ B)) 0 =
      fderiv ℝ (ψ ∘ (U ∘ B)) 0 := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hcomp := mfderiv_comp 0 hPsi (hUD.comp 0 hBD)
  rw [mfderiv_comp 0 hUD hBD, hBase, hB0] at hcomp
  rw [← partialChartFrame_toContinuousLinearMap ψ a hx, hFrame] at hcomp
  have hFinal := hd.fderiv.symm.trans (hread.symm.trans hcomp)
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun hFinal v
  change fiberDerivative (trineGluingChordReadout f D ψ) (trineSpatialFeatures f T q, 0) v = _ at hv
  change fiberDerivative (trineGluingChordReadout f D ψ) (trineSpatialFeatures f T q, 0) v =
    (mfderiv I₃ I₃ U a (mfderiv 𝓘(ℝ,Fibre) I₃ B 0 v) : Fibre) at hv
  rw [trineSpatialCompactTube_mfderiv_zero f T q v] at hv
  change fiberDerivative (trineGluingChordReadout f D ψ) (trineSpatialFeatures f T q, 0) v =
    trineSpatialInverseFlowEquiv D a q.2 (trineSpatialNativeCenterFrame f T q v)
  rw [trineSpatialInverseFlowEquiv_apply D a hRest]
  exact hv

end JainFirst.Pairwise.TrineAmbient
