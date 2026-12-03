module

public import JainFirst.Floer.RoundTrineDiscPhysicalFrame
public import JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundTrineDiscPhysicalFrame
import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.DiscLinearizationTrine
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscLinearization
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Actual completed-map variations in the round physical tube

The original represented Euclidean raw jet is the value of the
actual bounded coordinate readout. Consequently the frame inverse
from the finite tube gives the derivative along every represented
native chart direction at every point of the open tube.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 4000000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- At each source point, the exact completed real raw field is read in
the actual complex affine coordinates used by the physical tube. -/
@[expose]
def roundTrineDiscAffineValueL (hq : 2 < q) (i : Fin 3) (z : K) :
    RoundTrineDiscAmbientGraph (q := q) i →L[ℝ] V :=
  ((ContinuousMap.evalCLM ℝ z).comp (representativeL hq)).comp
    ((RoundTrineDiscWeakGraph hq i).subtypeL.comp (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap)

@[simp] theorem roundTrineDiscAffineValueL_apply (hq : 2 < q) (i : Fin 3)
    (z : K) (x : RoundTrineDiscAmbientGraph (q := q) i) :
    roundTrineDiscAffineValueL hq i z x = representativeL hq (roundTrineDiscAmbientWeakEquiv hq i x).val z := rfl

theorem roundTrineDiscAffineValueL_of_jet (hq : 2 < q) (i : Fin 3)
    (x : RoundTrineDiscAmbientGraph (q := q) i) (ξ : ℂ → T)
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hx : (x.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ) (z : K) :
    roundTrineDiscAffineValueL hq i z x = roundTrineAmbientLinear (ξ z) := by
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let L := roundTrineAmbientLinear
  have hG := compactDiscRawSlotMapLp_represented L.toContinuousLinearMap x.val hξ hx
  have hGV : (G x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rw [← hGV] at hG
  exact representativeL_compactDiscWeakL_of_represented (roundTrineNativePlanes i) hq
    (G x) (L ∘ ξ) (L.continuous.comp_continuousOn hξ.continuousOn) hG z

/-- All-base directional variation in the actual nonlinear map chart,
and literal embedded-brane tangent readout using the same frame. -/
theorem exists_roundTrineDiscFrameForNativeTube (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    {U : Set (RoundTrineDiscAmbientGraph (q := q) i)} (hU : IsOpen U)
    (map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct)
    (hd : ∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ d.symm d.target)
    (hread : ∀ x ∈ U, ∀ z : K,
      let s := roundTrineDiscAffineValueL hq i z x
      ((z : ℂ), s) ∈ d.target ∧ map x z = roundTrineNativeFibre i g d z s)
    (hgraph : ∀ x ∈ U, ∀ z : K, map x z ∈ (trineRotatedAffineChart i g).source ∧
      trineRotatedAffineChart i g (map x z) =
        representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z) :
    ∃ frame : ∀ x z, TangentSpace triangleModel (map x z) ≃L[ℝ] T,
      (∀ b ∈ U, ∀ z : K, ∀ v, roundTrineAmbientLinear (frame b z v) =
        fiberDerivative (roundTrineDiscFlattening i)
          (z, representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i b)).val z -
            triangleDiscCoordinates i z)
          (mfderiv triangleModel 𝓘(ℝ, V) (trineRotatedAffineChart i g) (map b z) v)) ∧
      (∀ b ∈ U, ∀ z : K,
        HasMFDerivAt 𝓘(ℝ, V) triangleModel (roundTrineNativeFibre i g d z)
          (roundTrineDiscAffineValueL hq i z b)
          ((frame b z).symm.toContinuousLinearMap.comp roundTrineAmbientLinear.symm.toContinuousLinearMap)) ∧
      (∀ b ∈ U, ∀ w : Circle, ∃ hb : map b w ∈ triangle, ∀ v,
        frame b w v ∈ roundTrineAmbientPlanes i w ↔
          v ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) ⟨map b w, hb⟩).range) ∧
      ∀ b ∈ U, ∀ (ξ : ℂ → T) (x : RoundTrineDiscAmbientGraph (q := q) i),
        ContDiffOn ℝ ∞ ξ closedDisc →
        (x.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ →
        ∀ z ∈ closedDisc, HasMFDerivAt 𝓘(ℝ) triangleModel (fun t : ℝ ↦ map (b + t • x) z) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame b z).symm (ξ z))) := by
  let X := RoundTrineDiscAmbientGraph (q := q) i
  let ψ := trineRotatedAffineChart i g
  let L := roundTrineAmbientLinear
  let F (z : K) := roundTrineNativeFibre i g d z
  let s (b : X) (z : K) := roundTrineDiscAffineValueL hq i z b
  let P (b : X) (z : K) (B : TangentSpace triangleModel (map b z) ≃L[ℝ] T) : Prop :=
    (∀ v, L (B v) = fiberDerivative (roundTrineDiscFlattening i)
      (z, (d.symm (z, s b z)).2) (mfderiv triangleModel 𝓘(ℝ, V) ψ (map b z) v)) ∧
    HasMFDerivAt 𝓘(ℝ, V) triangleModel (F z) (s b z)
      (B.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) ∧
    ∀ (w : Circle), (w : ℂ) = (z : ℂ) → ∀ hb : map b z ∈ triangle, ∀ v,
      B v ∈ roundTrineAmbientPlanes i w ↔
        v ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) ⟨map b z, hb⟩).range
  have hP (b : X) (hb : b ∈ U) (z : K) : ∃ B, P b z B := by
    obtain ⟨hs, hm⟩ := hread b hb z
    have hm' : map b z = F z (s b z) := hm
    obtain ⟨B, hB, hD, hT⟩ := exists_roundTrineDiscNativeFibreFrame i g d hd hC z (s b z) hs
    refine ⟨B, ?_, hD, ?_⟩
    · intro v
      rw [hm]
      exact hB v
    · intro w hw hmb v
      have hF : F z (s b z) ∈ triangle := by
        rw [← hm']
        exact hmb
      have h := hT w hw hF v
      have hp : (⟨F z (s b z), hF⟩ : TrineLevel) = ⟨map b z, hmb⟩ := Subtype.ext hm'.symm
      rw [hp] at h
      exact h
  classical
  let frame (b : X) (z : ℂ) : TangentSpace triangleModel (map b z) ≃L[ℝ] T :=
    if h : b ∈ U ∧ z ∈ K then (hP b h.1 ⟨z, h.2⟩).choose
    else tangentSpaceCastModel triangleModel (map b z)
  have hF' (b : X) (hb : b ∈ U) (z : K) : P b z (frame b z) := by
    have H : b ∈ U ∧ (z : ℂ) ∈ K := ⟨hb, z.property⟩
    simpa only [frame, dite_eq_left H] using (hP b hb z).choose_spec
  refine ⟨frame, ?_, (fun b hb z ↦ (hF' b hb z).2.1), ?_, ?_⟩
  · intro b hb z v
    have h := (hF' b hb z).1 v
    have hm := (hread b hb z).2
    have hG := (hgraph b hb z).2
    have hY : triangleDiscCoordinates i z + (d.symm (z, s b z)).2 ∈ ψ.target := by
      rw [trineRotatedAffineChart_target]
      trivial
    rw [hm] at hG
    change ψ (ψ.symm (triangleDiscCoordinates i z + (d.symm (z, s b z)).2)) = _ at hG
    have hRight := ψ.right_inv hY
    change ψ (ψ.symm.toPartialEquiv (triangleDiscCoordinates i z + (d.symm (z, s b z)).2)) =
      triangleDiscCoordinates i z + (d.symm (z, s b z)).2 at hRight
    have hdiff := (eq_sub_iff_add_eq).2 ((add_comm _ _).trans (hRight.symm.trans hG))
    rwa [hdiff] at h
  · intro b hb w
    let z := circleInclusion w
    have hSrc : map b (w : ℂ) ∈ ψ.source := (hgraph b hb z).1
    have hEq : ψ (map b (w : ℂ)) =
        representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i b)).val z := (hgraph b hb z).2
    have hB : ψ (map b (w : ℂ)) ∈ triangleChartLagrangian i := by
      rw [hEq]
      exact (e (roundTrineDiscAmbientWeakEquiv hq i b)).property w
    have hm : map b (w : ℂ) ∈ triangle := by
      have hM : ψ.symm (ψ (map b (w : ℂ))) ∈ triangle :=
        (trineRotatedAffineChart_symm_mem_triangle i g (ψ (map b (w : ℂ)))).2 hB
      have hLeft := ψ.left_inv hSrc
      change ψ.symm.toPartialEquiv (ψ (map b (w : ℂ))) = map b (w : ℂ) at hLeft
      exact hLeft ▸ hM
    exact ⟨hm, (hF' b hb z).2.2 w rfl hm⟩
  · intro b hb ξ x hξ hx z hz
    let z' : K := ⟨z, hz⟩
    let η (t : ℝ) : V := s b z' + t • L (ξ z)
    let B := frame b z
    have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight (L (ξ z))) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (L (ξ z))).const_add (s b z')
    have hη₀ : η 0 = s b z' := by simp [η]
    have hbase : HasMFDerivAt 𝓘(ℝ, V) triangleModel (F z') (η 0)
        (B.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) := by
      rw [hη₀]
      exact (hF' b hb z').2.1
    have hcurve : Continuous (fun t : ℝ ↦ b + t • x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hEvt : ∀ᶠ t : ℝ in 𝓝 0, b + t • x ∈ U :=
      hcurve.continuousAt.eventually (hU.mem_nhds (show b + (0 : ℝ) • x ∈ U by simpa using hb))
    have he : (fun t : ℝ ↦ map (b + t • x) z) =ᶠ[𝓝 0] F z' ∘ η := by
      filter_upwards [hEvt] with t ht
      rw [(hread _ ht z').2]
      change F z' (roundTrineDiscAffineValueL hq i z' (b + t • x)) = F z' (η t)
      rw [map_add, map_smul, roundTrineDiscAffineValueL_of_jet hq i x ξ hξ hx]
    apply ((hbase.comp 0 hη.hasMFDerivAt).congr_of_eventuallyEq he).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro t
    change ℝ at t
    change B.symm (L.symm (t • L (ξ z))) = t • B.symm (ξ z)
    rw [L.symm.map_smul, L.symm_apply_apply, B.symm.map_smul]

end JainFirst.NativeInterface.V2
