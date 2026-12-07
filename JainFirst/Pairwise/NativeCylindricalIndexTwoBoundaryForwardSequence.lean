module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSewnClass
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExterior
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Any cofinal sequence of the SAME literal forward corrections has
the exact signed retained class and both measured body limits.
Preexisting finitely many sequence values are harmless for the single
compact target set required by the actual class comparison. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance forwardSequenceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

local instance forwardSequenceFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E
local notation "Chart" => (PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At fixed original δ the geometric glue outputs themselves, with
exact exterior and middle same-chart fields, give both shifted
closed-strip body limits and the exact native class, without invoking
any converse boundary recovery or choosing other profiles. All
witnesses are extracted from one supplied cofinal family of actual
corrected packets. -/
theorem cylindrical_forward_sequence_geometry_and_class
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (u : Strip A middle output) (v : Strip A input middle) (w : ℕ → Strip A input output)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (hS : ∀ q : Square, S.compactTube (q,0) = u.map q)
    (hT : ∀ q : Square, T.compactTube (q,0) = v.map q)
    (ψ : Chart) (hψ : (0 : E) ∈ ψ.target) (hStationary : ∀ t, middle.val t = ψ.symm 0)
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (ℓ : ℕ → ℝ) (hℓ₀ : ∀ n, 2 ≤ ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (B : ℕ → Bool → ℝ → Submodule ℝ E)
    (U : ∀ n, SpatialStripTube I (M := M) δ (B n)) (x : ∀ n, StripW1p δ (B n) 4)
    (hPacket : ∀ᶠ n in atTop, x n ∈ (U n).region ∧
      (U n).tube = DirectSplice.tube ψ S T eL eR (ℓ n) ∧ (w n).map = (U n).map (x n))
    (hRead : ∀ᶠ n in atTop, ∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ y ∈ ball (0 : E) N.radius,
      DirectSplice.coordinate ψ S T eL eR (ℓ n) z y = compactChordSplice F₀ F₁ eL eR
        ((a (stripParameter (z.1+ℓ n),chordParameter z.2),
          b (stripParameter (z.1-ℓ n),chordParameter z.2),pregluingCutoff z.1),y) ∧
      (z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T (ℓ n) z).1.IsInvertible ∧
        S.tube (z+(ℓ n,0),eL y) ∈ ψ.source) ∧
      (1 ≤ z.1 → (DirectSplice.fibreJacobian ψ S T (ℓ n) z).2.IsInvertible ∧
        T.tube (z-(ℓ n,0),eR y) ∈ ψ.source))
    (hSmall : Tendsto (fun n ↦ ‖(U n).fullBoundedValue (x n)‖) atTop (𝓝 0)) :
    (∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(-ℓ n,0))) (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(ℓ n,0))) (stripMap v.map) atTop K) ∧
    (∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass) := by
  obtain ⟨Rmax,hRmax,hHit⟩ := Metric.isOpen_iff.1 ψ.open_target (0 : E) hψ
  let R := Rmax/2
  have hR : 0 < R := half_pos hRmax
  have hChart : closedBall (0 : E) R ⊆ ψ.target := by
    intro q hq
    exact hHit ((mem_closedBall.1 hq).trans_lt (by dsimp [R]; linarith))
  have hNeck : ∀ᶠ n in atTop, x n ∈ (U n).region ∧
      (U n).tube = DirectSplice.tube ψ S T eL eR (ℓ n) ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ y ∈ ball (0 : E) N.radius,
        DirectSplice.coordinate ψ S T eL eR (ℓ n) z y = compactChordSplice F₀ F₁ eL eR
          ((a (stripParameter (z.1+ℓ n),chordParameter z.2),
            b (stripParameter (z.1-ℓ n),chordParameter z.2),pregluingCutoff z.1),y)) ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ y ∈ ball (0 : E) N.radius,
        (z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T (ℓ n) z).1.IsInvertible ∧
          S.tube (z+(ℓ n,0),eL y) ∈ ψ.source) ∧
        (1 ≤ z.1 → (DirectSplice.fibreJacobian ψ S T (ℓ n) z).2.IsInvertible ∧
          T.tube (z-(ℓ n,0),eR y) ∈ ψ.source)) := by
    filter_upwards [hPacket,hRead] with n hn hr
    exact ⟨hn.1,hn.2.1,fun z hz hs y hy ↦ (hr z hz hs y hy).1,fun z hz hs y hy ↦ (hr z hz hs y hy).2⟩
  have hMid (ε : ℝ) (hε : 0 < ε) :=
    cylindrical_correctedMiddle_close_and_compact S T ψ a b N hψ ℓ hℓ B U x hNeck hSmall hR hChart hε
  obtain ⟨K,hK,huK,hvK,hKevent⟩ := cylindrical_forward_exists_compact_image S T u v hS hT ψ eL eR
    ℓ B U x w hPacket hSmall hChart
    ((hMid 1 one_pos).mono fun n hn z hz hs ↦ (hn z hz hs).1)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hKevent
  let K' : Set M := K ∪ ⋃ k : Fin n₀, range (w k.val).map
  have hK' : IsCompact K' := hK.union (isCompact_iUnion fun k ↦ isCompact_range (w k.val).map.continuous)
  have hwK' (n : ℕ) : range (w n).map ⊆ K' := by
    intro y hy
    by_cases hn : n₀ ≤ n
    · exact Or.inl (hn₀ n hn hy)
    · exact Or.inr (mem_iUnion.2 ⟨⟨n,lt_of_not_ge hn⟩,hy⟩)
  have hOuter (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      (∀ z ∈ closedStrip, z.1 ≤ -1 →
        dist (stripMap (w n).map z) (stripMap u.map (z+(ℓ n,0))) < ε) ∧
      (∀ z ∈ closedStrip, 1 ≤ z.1 →
        dist (stripMap (w n).map z) (stripMap v.map (z-(ℓ n,0))) < ε) := by
    obtain ⟨η,hη,hMod⟩ := cylindrical_uniform_correctedExterior S T u.map v.map hS hT ψ eL eR hε
    filter_upwards [hPacket,hSmall.eventually (gt_mem_nhds hη)] with n hn hs
    rw [hn.2.2]
    exact hMod (ℓ n) (U n) (x n) hn.1 hn.2.1 hs
  have hCentral (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ closedStrip, |z.1| ≤ 1 →
      dist (stripMap (w n).map z) (middle.val (chordParameter z.2)) < ε := by
    filter_upwards [hPacket,hMid ε hε] with n hn hc
    intro z hz hBand
    rw [hn.2.2,hStationary]
    exact (hc z hz hBand).2.2
  refine ⟨?_,cylindrical_forward_eventually_polygonClass_eq_sum retracts hK' hClosed₀ hClosed₁
    u v w (fun _ hz ↦ Or.inl (huK hz)) (fun _ hz ↦ Or.inl (hvK hz)) hwK'
    ℓ hℓ₀ hℓ hOuter hCentral⟩
  intro K'' hK'' hStrip
  obtain ⟨hLeft,hRight⟩ := cylindrical_correctedExterior_tendsto_shifted S T u.map v.map hS hT ψ eL eR
    ℓ hℓ B U x (hPacket.mono fun n hn ↦ ⟨hn.1,hn.2.1⟩) hSmall hK'' hStrip
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hPacket,Metric.tendstoUniformlyOn_iff.1 hLeft ε hε] with n hn hL z hz
    rw [hn.2.2]
    exact hL z hz
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hPacket,Metric.tendstoUniformlyOn_iff.1 hRight ε hε] with n hn hR z hz
    rw [hn.2.2]
    exact hR z hz

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_sequence_geometry_and_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_sequence_geometry_and_class
