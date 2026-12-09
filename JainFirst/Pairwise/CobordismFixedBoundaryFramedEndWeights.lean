module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights

/-!
# The same allowable weight interval in the chosen physical strip frame

For each zero-H chord, the finite physical interval transports to every
later choice of strip frame by exact completed conjugacy. The time
principal is the entire genuine time path, and the same end supplies the
constant compatible transverse reference used on the compact core.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W} {u₀ : C(Square, M)}

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))

/-- The two original endpoint planes read in the later chosen physical
ambient centre frame at this end. -/
def cobordismFixedBoundary_framedEndpointPlanes
    (F : CobordismFixedBoundaryAmbientFrame i u₀) (d : Bool)
    (j₀ : N₀ → M) (j₁ : N₁ → M) (p : N₀) (q : N₁) (b : Bool) (s : ℝ) : Submodule ℝ E :=
  (cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q b s).map
    (F.frame (side d, mid)).symm.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I.Boundaryless] [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The two model inverse facts at a fixed physical point pass to the
chosen strip frame with no change of the allowable weight. -/
theorem cobordismFixedBoundary_framedEndpointWeights_of_physical
    (F : CobordismFixedBoundaryAmbientFrame i u₀) (d : Bool) (p : N₀) (q : N₁)
    (M : Lp Symbol ∞ ν) (δ : ℝ)
    (hM : ∀ᵐ z ∂ν, ∀ v : Jet, M z v = v.2.1 +
      (cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) z.2).toLinearMap.toContinuousLinearMap v.2.2)
    (hInv : (stripJetOperator δ
      (cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q) 4 M).IsInvertible)
    (hRef : (stripConstantPrincipal
      (cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) 0).toLinearMap.toContinuousLinearMap
      δ (cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q) 4).IsInvertible) :
    let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ p q
    let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
    ∃ B : Lp Symbol ∞ ν, (∀ᵐ z ∂ν, ∀ v : Jet, B z v = v.2.1 + J z.2 v.2.2) ∧
      (stripJetOperator δ Q 4 B).IsInvertible ∧ (stripConstantPrincipal (J 0) δ Q 4).IsInvertible := by
  let e : E ≃L[ℝ] E := (F.frame (side d, mid)).symm
  let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q
  let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
  let K (t : ℝ) := (cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) t).toLinearMap.toContinuousLinearMap
  have he (t : ℝ) (v : E) : J t (e v) = e (K t v) := by
    change ((cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) t).transport
      e.toLinearEquiv) (e v) = e (cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) t v)
    rw [AlmostComplexStructure.transport_apply]
    change e (cobordismFixedBoundary_physicalEndpointComplex A (u₀ (side d, mid)) t (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  refine ⟨cobordismFixedBoundary_endWeightSymbolTransport e M, ?_,
    (cobordismFixedBoundary_endWeightTransport_isInvertible e P M δ).2 hInv,
    (stripConstantPrincipal_properties_of_constantFibreEquiv e (K 0) (J 0) (fun v ↦ (he 0 v).symm)
      δ P 4).2.2.mp hRef⟩
  filter_upwards [hM, cobordismFixedBoundary_endWeightSymbolTransport_ae e M] with z hz hT
  intro v
  have h := hT (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
  change cobordismFixedBoundary_endWeightSymbolTransport e M z
      (e (e.symm v.1), e (e.symm v.2.1), e (e.symm v.2.2)) =
    e (M z (e.symm v.1, e.symm v.2.1, e.symm v.2.2)) at h
  simp only [e.apply_symm_apply] at h
  rw [h, hz, map_add, e.apply_symm_apply]
  rw [← he z.2, e.apply_symm_apply]

set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

omit [FiniteDimensional ℝ W] in
/-- One weight window chosen before any genuine strip, chosen frame or
ordered ends gives the exact two inverse models in the original framed
trace coordinates. -/
theorem exists_cobordismFixedBoundary_uniform_framedEndpointWeights
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (hFinite : Finite Ch)
    (hTrans : ∀ (g : Ch) (p : N₀) (q : N₁),
      j₀ p = g.val chordStart → j₁ q = g.val chordStart → Transverse p q) :
    ∃ η > (0 : ℝ), ∀ {input output : Ch} (u : Strip A input output)
      (F : CobordismFixedBoundaryAmbientFrame i u.map) (d : Bool)
      (p : N₀) (q : N₁) (_hp : j₀ p = u.map (side d, mid)) (_hq : j₁ q = u.map (side d, mid)),
      let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ p q
      let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
      ∀ δ : ℝ, |δ| < η → ∃ B : Lp Symbol ∞ ν, (∀ᵐ z ∂ν, ∀ v : Jet, B z v = v.2.1 + J z.2 v.2.2) ∧
        (stripJetOperator δ Q 4 B).IsInvertible ∧ (stripConstantPrincipal (J 0) δ Q 4).IsInvertible := by
  obtain ⟨η, hη, hModels⟩ := exists_cobordismFixedBoundary_finite_physicalEndpointWeights
    hω hJ₀ hL₀ hL₁ hZero hFinite hTrans
  refine ⟨η, hη, ?_⟩
  intro input output u F d p q hp hq
  let g := if d then input else output
  have hEnd : u.map (side d, mid) = g.val chordStart := by
    cases d
    · exact (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
    · exact (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
  obtain ⟨M, hM, hInv⟩ := hModels g (hp.trans hEnd) (hq.trans hEnd)
  intro Q J δ hδ
  obtain ⟨hi, href⟩ := hInv δ hδ
  exact cobordismFixedBoundary_framedEndpointWeights_of_physical (A := A) (j₀ := j₀) (j₁ := j₁)
    F d p q M δ (by rw [hEnd]; exact hM) hi (by rw [hEnd]; exact href)

end JainFirst.Pairwise
