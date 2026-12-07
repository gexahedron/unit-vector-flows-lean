module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTracePlane
public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource

/-!
# Physical source trace of the direct noncompact cylindrical splice

On the two literal exteriors the planes are the original translated
trace planes. In the middle they are the pullback of the SAME Darboux
plane by the actual blended fibre differential. The computed gauge maps
between these physical planes; in particular this is not a replacement
with a fixed model trace on the exteriors.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open TauCeti.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
def traceSpliceTime (b : Bool) : ℝ := if b then 1 else 0

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- The actual direct source planes preserve the unchanged shifted
exterior brane planes and the direct nonlinear middle trace. -/
def tracePlanes (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ) (b : Bool) (s : ℝ) :
    Submodule ℝ E :=
  if s ≤ -1 then (P b (s+ℓ)).comap eL.toLinearMap
  else if 1 ≤ s then (Q b (s-ℓ)).comap eR.toLinearMap else
    (B b).comap (movingFrame ψ S T eL eR ℓ (s,traceSpliceTime b)).toLinearMap

omit [FiniteDimensional ℝ E] in
/-- Pullbacks of one physical plane compare by the literal relative
coordinate gauge `sourceMap⁻¹ ∘ to`. -/
theorem relativeGauge_mem_comap_iff (B : Submodule ℝ E)
    (sourceMap targetMap : E →L[ℝ] E) (hFrom : sourceMap.IsInvertible) (x : E) :
    sourceMap.inverse (targetMap x) ∈ B.comap sourceMap.toLinearMap ↔ x ∈ B.comap targetMap.toLinearMap := by
  change sourceMap (sourceMap.inverse (targetMap x)) ∈ B ↔ targetMap x ∈ B
  rw [hFrom.self_apply_inverse]

omit [I.Boundaryless] in
/-- On the common chart the direct nonlinear displaced map satisfies the
actual original curved side, including at the join with the two exterior
tubes. The interior trace uses exactly the moving fibre Jacobian. -/
theorem tube_mem_trace
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ) (L : Bool → Set M)
    {r r₀ r₁ : ℝ}
    (hLMap : MapsTo eL (ball 0 r) (ball 0 r₀))
    (hRMap : MapsTo eR (ball 0 r) (ball 0 r₁))
    (hTraceS : ∀ b : Bool, ∀ s : ℝ, ∀ y ∈ (P b s : Set E), y ∈ ball 0 r₀ →
      S.tube ((s,traceSpliceTime b),y) ∈ L b)
    (hTraceT : ∀ b : Bool, ∀ s : ℝ, ∀ y ∈ (Q b s : Set E), y ∈ ball 0 r₁ →
      T.tube ((s,traceSpliceTime b),y) ∈ L b)
    (hFlat : ∀ b, ψ.toOpenPartialHomeomorph.IsImage (L b) (B b))
    (b : Bool) (s : ℝ) (x : E) (hx : x ∈ ball 0 r)
    (hPlane : x ∈ tracePlanes ψ S T eL eR B ℓ b s)
    (hMiddle : -1 < s → s < 1 →
      let z : Point := (s,traceSpliceTime b)
      let K := fibreJacobian ψ S T ℓ z
      let J := movingFrame ψ S T eL eR ℓ z
      let yL := K.1.inverse (J x)
      let yR := K.2.inverse (J x)
      K.1.IsInvertible ∧ K.2.IsInvertible ∧
      (∀ y, K.1 y ∈ B b ↔ y ∈ P b (s+ℓ)) ∧
      (∀ y, K.2 y ∈ B b ↔ y ∈ Q b (s-ℓ)) ∧
      yL ∈ ball 0 r₀ ∧ yR ∈ ball 0 r₁ ∧
      S.tube ((s+ℓ,traceSpliceTime b),yL) ∈ ψ.source ∧ T.tube ((s-ℓ,traceSpliceTime b),yR) ∈ ψ.source ∧
      coordinate ψ S T eL eR ℓ z x ∈ ψ.target) :
    tube ψ S T eL eR ℓ ((s,traceSpliceTime b),x) ∈ L b := by
  by_cases hs : s ≤ -1
  · rw [tube_left ψ S T eL eR ℓ _ hs,Prod.mk_add_mk,add_zero]
    rw [tracePlanes,ite_eq_left hs] at hPlane
    exact hTraceS b (s+ℓ) (eL x) hPlane (hLMap hx)
  · by_cases ht : 1 ≤ s
    · rw [tube_right ψ S T eL eR ℓ _ ht,Prod.mk_sub_mk,sub_zero]
      rw [tracePlanes,ite_eq_right hs,ite_eq_left ht] at hPlane
      exact hTraceT b (s-ℓ) (eR x) hPlane (hRMap hx)
    · let z : Point := (s,traceSpliceTime b)
      let K := fibreJacobian ψ S T ℓ z
      let J := movingFrame ψ S T eL eR ℓ z
      let yL := K.1.inverse (J x)
      let yR := K.2.inverse (J x)
      obtain ⟨hKL,hKR,hPL,hPR,hBL,hBR,hSL,hSR,hX⟩ := hMiddle (lt_of_not_ge hs) (lt_of_not_ge ht)
      rw [tracePlanes,ite_eq_right hs,ite_eq_right ht] at hPlane
      have hFrame : J x ∈ B b := hPlane
      have hLeft : yL ∈ P b (s+ℓ) := (hPL yL).1 (by
        change K.1 (K.1.inverse (J x)) ∈ B b
        rwa [hKL.self_apply_inverse])
      have hRight : yR ∈ Q b (s-ℓ) := (hPR yR).1 (by
        change K.2 (K.2.inverse (J x)) ∈ B b
        rwa [hKR.self_apply_inverse])
      have hChartL : S.coordinateTube ψ ((z + (ℓ,0)),yL) ∈ B b := by
        change ψ (S.tube ((s+ℓ,traceSpliceTime b+0),yL)) ∈ B b
        rw [add_zero]
        exact ((hFlat b).apply_mem_iff hSL).2 (hTraceS b _ _ hLeft hBL)
      have hChartR : T.coordinateTube ψ ((z - (ℓ,0)),yR) ∈ B b := by
        change ψ (T.tube ((s-ℓ,traceSpliceTime b-0),yR)) ∈ B b
        rw [sub_zero]
        exact ((hFlat b).apply_mem_iff hSR).2 (hTraceT b _ _ hRight hBR)
      have hCoord : coordinate ψ S T eL eR ℓ z x ∈ B b :=
        coordinate_mem_plane ψ S T eL eR ℓ z x (B b) hChartL hChartR
      change tube ψ S T eL eR ℓ (z,x) ∈ L b
      simp only [tube,z,hs,ht,↓reduceIte]
      exact ((hFlat b).symm_apply_mem_iff hX).2 hCoord

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The actual spliced trace equals the pullback of the common stationary
plane by the computed centre frame even on the two plateau overlaps.
This aligns the central gauge with the true shifted exterior traces
there, rather than only on the open middle. -/
theorem tracePlanes_eq_common_comap_of_same_chart
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ) (b : Bool) (s : ℝ)
    (hL : ∀ x, (fibreJacobian ψ S T ℓ (s,traceSpliceTime b)).1 x ∈ B b ↔ x ∈ P b (s+ℓ))
    (hR : ∀ x, (fibreJacobian ψ S T ℓ (s,traceSpliceTime b)).2 x ∈ B b ↔ x ∈ Q b (s-ℓ)) :
    tracePlanes ψ S T eL eR B ℓ b s =
      (B b).comap (movingFrame ψ S T eL eR ℓ (s,traceSpliceTime b)).toLinearMap := by
  by_cases hs : s ≤ -1
  · have hs' : 1 ≤ -s := by linarith
    rw [tracePlanes,ite_eq_left hs]
    ext x
    change eL x ∈ P b (s+ℓ) ↔ movingFrame ψ S T eL eR ℓ (s,traceSpliceTime b) x ∈ B b
    simpa only [movingFrame,pregluingCutoff_of_le_neg_one hs,pregluingCutoff_of_one_le hs',
      one_smul,zero_smul,add_zero,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using
        (hL (eL x)).symm
  · by_cases ht : 1 ≤ s
    · have ht' : -s ≤ -1 := by linarith
      rw [tracePlanes,ite_eq_right hs,ite_eq_left ht]
      ext x
      change eR x ∈ Q b (s-ℓ) ↔ movingFrame ψ S T eL eR ℓ (s,traceSpliceTime b) x ∈ B b
      simpa only [movingFrame,pregluingCutoff_of_one_le ht,pregluingCutoff_of_le_neg_one ht',
        one_smul,zero_smul,zero_add,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using
          (hR (eR x)).symm
    · simp only [tracePlanes,hs,ht,↓reduceIte]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.relativeGauge_mem_comap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.relativeGauge_mem_comap_iff

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_mem_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_mem_trace

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tracePlanes_eq_common_comap_of_same_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tracePlanes_eq_common_comap_of_same_chart
