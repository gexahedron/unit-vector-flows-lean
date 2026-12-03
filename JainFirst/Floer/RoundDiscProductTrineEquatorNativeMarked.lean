module

public import JainFirst.Floer.RoundDiscProductTrineEquatorMarked
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
public import JainFirst.Floer.RoundDiscProductZeroDomain
import all JainFirst.Floer.RoundDiscProductTrineEquatorMarked
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductZeroDomain
import all JainFirst.Floer.RoundTrineDiscOffShellChart

import all JainFirst.Floer.RoundDiscProductTube

/-! Native product slice zeros, with the original normalized marked quotient. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 105000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- The source is literally the zeros of the completed product section in its
single moving-factor slice. The normalized chart transports them to actual
conformal orbits of the full class, with literal physical recovery. -/
theorem exists_roundTrineDiscEquatorNativeMarkedChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (a : Circle) :
    ∃ (d : RoundTrineDiscOffShellChart hq i g),
      let σ := roundDiscProductSlice (Q := roundDiscEquatorNativePlanes) (roundTrineDiscAmbientSlice hq i)
      let f := roundDiscProductResidual (roundTrineDiscAmbientResidual hq i d.e) roundDiscEquatorNativeResidual
      let Z := {x : σ.ker // f x.val = 0}
      ∃ (h₀ : f 0 = 0) (C : OpenPartialHomeomorph Z (DiscModuli Jₚ 1 Β(i,a))),
        (⟨0, h₀⟩ : Z) ∈ C.source ∧
          C ⟨0, h₀⟩ = Quotient.mk _
            (roundDiscMarkedConstantProduct triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
              (trineDiagonalBasis i) (triangleRotatedReference i g) (roundDiscSphereEquatorPoint a)) ∧
          ∀ x ∈ C.source,
            ∃ v : MarkedDisc Jₚ 1 Β(i,a),
              (v.mark 0 : ℂ) = 1 ∧ C x = Quotient.mk _ v ∧
              EqOn v.map.val.toFun
                (roundDiscProductMap d.map (roundDiscEquatorNativeMap hq a) x.val.val) closedDisc := by
  obtain ⟨d, Q, hQ₀, hQref, hQ⟩ := exists_roundTrineDiscEquatorMarkedChart hq i g a
  let E := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
  let σ := roundTrineDiscAmbientSlice hq i
  let f := roundTrineDiscAmbientResidual hq i d.e
  let b := roundDiscEquatorNativeResidual (q := q)
  let σ' := roundDiscProductSlice (Q := roundDiscEquatorNativePlanes) σ
  let f' := roundDiscProductResidual f b
  let X := {x : σ.ker // f x.val = 0}
  let Z := {x : σ'.ker // f' x.val = 0}
  let H₁ : Z ≃ₜ (X × b.ker) := roundDiscProductSlicedZeroHomeomorph σ f b
  let H₂ : (X × b.ker) ≃ₜ (X × ℝ) :=
    (Homeomorph.refl X).prodCongr (roundDiscEquatorNativeKernelEquiv hq).toHomeomorph
  let H := H₁.trans H₂
  let C := H.toOpenPartialHomeomorph.trans Q
  have h₀ : f' 0 = 0 := by
    apply (roundDiscProductResidual_eq_zero f b 0).2
    change f (E 0).1 = 0 ∧ b (E 0).2 = 0
    rw [E.map_zero]
    exact ⟨d.residual_zero, b.map_zero⟩
  let x₀ : Z := ⟨0, h₀⟩
  have hSplit₀ : H₁ x₀ = ((⟨0, d.residual_zero⟩ : X), 0) := by
    have Hval := roundDiscProductSlicedZeroHomeomorph_val σ f b x₀
    change ((H₁ x₀).1.val.val, (H₁ x₀).2.val) = E 0 at Hval
    rw [E.map_zero] at Hval
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst Hval)))
      (Subtype.ext (congrArg Prod.snd Hval))
  have hH₀ : H x₀ = ((⟨0, d.residual_zero⟩ : X), 0) := by
    change H₂ (H₁ x₀) = _
    rw [hSplit₀]
    exact Prod.ext rfl ((roundDiscEquatorNativeKernelEquiv hq).map_zero)
  refine ⟨d, h₀, C, ?_, ?_, ?_⟩
  · refine ⟨trivial, ?_⟩
    change H x₀ ∈ Q.source
    rw [hH₀]
    exact hQ₀
  · change Q (H x₀) = _
    rw [hH₀]
    exact hQref
  · intro x hx
    have hxQ : H x ∈ Q.source := hx.2
    obtain ⟨v, hMark, hClass, he⟩ := hQ (H x) hxQ
    refine ⟨v, hMark, ?_, ?_⟩
    · change Q (H x) = Quotient.mk _ v
      exact hClass
    intro z hz
    let y := H₁ x
    have Hval := roundDiscProductSlicedZeroHomeomorph_val σ f b x
    change (y.1.val.val, y.2.val) = E x.val.val at Hval
    have hR := he hz
    change v.map.val z = (d.map y.1.val.val z,
      (roundDiscEquatorRealPoint a (roundDiscEquatorNativeKernelEquiv hq y.2)).val) at hR
    have hK := roundDiscEquatorNativeKernel_value hq y.2 ⟨z, hz⟩
    have hb : (roundDiscEquatorRealPoint a (roundDiscEquatorNativeKernelEquiv hq y.2)).val =
        roundDiscEquatorNativeMap hq a y.2.val z := by
      rw [roundDiscEquatorNativeMap, dite_eq_left hz]
      change (roundDiscEquatorCoordinate a).symm (roundDiscEquatorNativeKernelEquiv hq y.2 : ℂ) =
        (roundDiscEquatorCoordinate a).symm (roundDiscEquatorModelLinear
          (roundDiscEquatorNativeValue hq y.2.val ⟨z, hz⟩))
      rw [hK]
    rw [hb] at hR
    change v.map.val z = (d.map (E x.val.val).1 z, roundDiscEquatorNativeMap hq a (E x.val.val).2 z)
    exact hR.trans (congrArg (fun p : RoundTrineDiscAmbientGraph (q := q) i × RoundDiscEquatorNativeGraph (q := q) ↦
      (d.map p.1 z, roundDiscEquatorNativeMap hq a p.2 z)) Hval)

end JainFirst.NativeInterface.V2
