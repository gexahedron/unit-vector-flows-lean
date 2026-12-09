module

public import JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
public import JainFirst.NativeInterface.V2.HarmonicTransportedEndFrame
public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
import all JainFirst.Floer.V4.PolygonCharts.AffineEndClip
import all JainFirst.Floer.PerturbationConditions

/-! Clipping longitudinal source coordinates preserves every actual residual coefficient. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)
local notation "R" => harmonicAffineEndRadii d₀.val hn

private theorem harmonicPhysicalDirection_on_chart (p : B) (i : Fin (n+1)) (partner : Bool)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i=0))) :
    harmonicPhysicalDirection hn d₀ δ partner (p,((R).chart i).toFun q) =
      fderivWithin ℝ (((A).radii p).chart i).toFun (endHalfStrip (decide (i=0))) q
        (if partner then (0,1) else (1,0)) := by
  unfold harmonicPhysicalDirection
  rw [harmonicTransportedFrame_on_chart hn d₀ δ p i hq]
  cases partner
  · rfl
  · simp only [ite_true]
    rw [((A).radii p).chart_fderivWithin_apply i hq, ((A).radii p).chart_fderivWithin_apply i hq]
    simp [equivRealProdCLM_symm_apply]

section Ends

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "G" => blockFloerGeometry P J hJ degree
local notation "D₀" => FloerGeometry.polygonData (blockFloerGeometry P J hJ degree) n X (Subtype.val d₀)

/-- The exact pushed Hamiltonian contractions are `0` and the prescribed pair
Hamiltonian at the same time, throughout the whole collar. -/
theorem harmonicDirectionalHamiltonian_on_chart {p : B} (hp : p ∈ (A).transportParameters)
    (i : Fin (n+1)) (partner : Bool) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i=0))) (x : M) :
    harmonicDirectionalHamiltonian hn d₀ δ P X partner (p,((R).chart i).toFun q) x =
      if partner then ((G).stripDataAtEnd X i).hamiltonian (q.2,x) else 0 := by
  let Q := (G).polygonData n X ((A).domain p)
  let U := endHalfStrip (decide (i=0))
  have hEq : EqOn (Q.endChart i).toFun (((A).radii p).chart i).toFun U :=
    fun _ h ↦ blockFloerGeometry_chart ((A).domain p) hn P X J hJ degree i h.2
  have hMap : (A).discTransport p (((R).chart i).toFun q) = (Q.endChart i).toFun q :=
    ((A).discTransport_chart p i hq).trans (hEq hq).symm
  have hS := ((R).chart i).mapsTo_surface hq
  rw [harmonicDirectionalHamiltonian_eq_native hn d₀ δ P J hJ degree X hp hS,
    hMap, harmonicPhysicalDirection_on_chart hn d₀ δ p i partner hq, ← fderivWithin_congr' hEq hq]
  have h := (blockFloerGeometry_matchesEnds P J hJ degree n X ((A).domain p) i q hq x).1
  cases partner
  · simpa only [Bool.false_eq_true, ite_false, PolygonData.hamiltonianForm_apply, zero_mul] using h (1,0)
  · simpa only [Bool.true_eq, ite_true, PolygonData.hamiltonianForm_apply, one_mul] using h (0,1)

/-- The actual moving endomorphism is exactly the prescribed ordered pair at that time. -/
theorem harmonicBlockTransportedStructure_on_chart {p : B} (hp : p ∈ (A).transportParameters)
    (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i=0))) (x : M) :
    (harmonicBlockTransportedStructure hn d₀ P J hJ X (p,((R).chart i).toFun q)).toEndomorphism x =
      ((G).stripDataAtEnd X i).complexStructure.tangentEndomorphism (q.2,x) := by
  have hS := ((R).chart i).mapsTo_surface hq
  have hτ : (A).discTransport p (((R).chart i).toFun q) = (((A).radii p).chart i).toFun q :=
    (A).discTransport_chart p i hq
  have hEnd : ((((G).polygonData n X ((A).domain p)).endChart i).toFun q) =
      (((A).radii p).chart i).toFun q := blockFloerGeometry_chart ((A).domain p) hn P X J hJ degree i hq.2
  rw [harmonicBlockTransportedStructure_eq_native hn d₀ P J hJ degree X hp hS, hτ, ← hEnd]
  exact (blockFloerGeometry_matchesEnds P J hJ degree n X ((A).domain p) i q hq x).2

end Ends

private theorem harmonicClip_preserves_time_function {Y : Type*} (F : ℂ → Y)
    (T : Fin (n+1) → ℝ → Y) {cutoff : ℝ} (hc : 0 ≤ cutoff)
    (hT : ∀ i q, q ∈ endHalfStrip (decide (i=0)) → F (((R).chart i).toFun q) = T i q.2)
    {w : ℂ} (hw : w ∈ d₀.val.surface) : F ((R).clippedSource cutoff w) = F w := by
  by_cases h : ∃ i : Fin (n+1), AffineEndRadii.endLengthExceeds (decide (i=0)) cutoff ((R).chartCoordinate i w).1
  · obtain ⟨i,hi⟩ := h
    let q := (R).chartCoordinate i w
    let q' := (collarLengthClip (decide (i=0)) cutoff q.1,q.2)
    have hqClosed := (R).chartCoordinate_mem_closedStrip i hw
    have hq : q ∈ endHalfStrip (decide (i=0)) := AffineEndRadii.endHalfStrip_of_endLengthExceeds hc hqClosed hi
    have hq' : q' ∈ endHalfStrip (decide (i=0)) := AffineEndRadii.clipped_mem_endHalfStrip hc hqClosed hi
    rw [(R).clippedSource_eq_chart cutoff hc i hw hi]
    exact (hT i q' hq').trans ((hT i q hq).symm.trans (congrArg F ((R).chart_chartCoordinate i hw)))
  · rw [(R).clippedSource_eq_self_of_no_deep cutoff hw (not_exists.1 h)]

theorem harmonicTransportedPartner_clipped_eq {p : B} (hp : p ∈ (A).transportParameters)
    {cutoff : ℝ} (hc : 0 ≤ cutoff) {w : ℂ} (hw : w ∈ d₀.val.surface) :
    harmonicTransportedPartner hn d₀ δ (p,(R).clippedSource cutoff w) =
      harmonicTransportedPartner hn d₀ δ (p,w) :=
  harmonicClip_preserves_time_function hn d₀ (fun z ↦ harmonicTransportedPartner hn d₀ δ (p,z))
    (fun _ _ ↦ (0,1)) hc (fun i _ h ↦ harmonicTransportedPartner_on_chart hn d₀ δ hp i h) hw

section Clipped

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "G" => blockFloerGeometry P J hJ degree

include hJ degree in
theorem harmonicDirectionalHamiltonian_clipped_eq {p : B} (hp : p ∈ (A).transportParameters)
    {cutoff : ℝ} (hc : 0 ≤ cutoff) {w : ℂ} (hw : w ∈ d₀.val.surface) (partner : Bool) (x : M) :
    harmonicDirectionalHamiltonian hn d₀ δ P X partner (p,(R).clippedSource cutoff w) x =
      harmonicDirectionalHamiltonian hn d₀ δ P X partner (p,w) x :=
  harmonicClip_preserves_time_function hn d₀ (fun z ↦ harmonicDirectionalHamiltonian hn d₀ δ P X partner (p,z) x)
    (fun i t ↦ if partner then ((G).stripDataAtEnd X i).hamiltonian (t,x) else 0) hc
    (fun i _ h ↦ harmonicDirectionalHamiltonian_on_chart hn d₀ δ P J hJ degree X hp i partner h x) hw

include degree in
theorem harmonicBlockTransportedStructure_clipped_eq {p : B} (hp : p ∈ (A).transportParameters)
    {cutoff : ℝ} (hc : 0 ≤ cutoff) {w : ℂ} (hw : w ∈ d₀.val.surface) (x : M) :
    (harmonicBlockTransportedStructure hn d₀ P J hJ X (p,(R).clippedSource cutoff w)).toEndomorphism x =
      (harmonicBlockTransportedStructure hn d₀ P J hJ X (p,w)).toEndomorphism x :=
  harmonicClip_preserves_time_function hn d₀ (fun z ↦ (harmonicBlockTransportedStructure hn d₀ P J hJ X (p,z)).toEndomorphism x)
    (fun i t ↦ ((G).stripDataAtEnd X i).complexStructure.tangentEndomorphism (t,x)) hc
    (fun i _ h ↦ harmonicBlockTransportedStructure_on_chart hn d₀ P J hJ degree X hp i h x) hw

end Clipped
end JainFirst.NativeInterface.V2
