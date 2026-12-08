module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalInsertion

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowing
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual

/-! A genuine comparable terminal sphere or signed half-plane curve
on an adjacent intermediate annulus contradicts actual-map maximality. The inserted terminal must supply its own
signed native shape and genuinely convergent physical jets; all old
charts keep their original shape and jets on the refined clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

private theorem native_lens_domain_closed {S : Set ℂ}
    (h : S = univ ∨ S = boundaryHalfPlane) : IsClosed S := by
  rcases h with rfl | rfl
  · exact isClosed_univ
  · exact isClosed_le continuous_const continuous_im

/-- No actual comparable candidate at an adjacent intermediate scale
survives maximal native packing. Its original positive compact charge
in the complement of the growing old trim tests is constructed here,
not supplied as a premise. -/
theorem FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAdjacent : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newShape : NativePhysicalChartShape C.center C.scale C.domain)
    (newMap : NativePhysicalAffineMapReadback u P.subsequence C.center C.scale C.map C.domain C.exceptional)
    (newAnchor : NativeAffineRootAnchor (a (level root) ∘ R.select) C.center C.scale (p root))
    {offset : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hOffset : Tendsto (fun n ↦ (C.center n-P.center inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hScale : Tendsto (fun n ↦ C.scale n/d n) atTop (𝓝 ratio)) :
    False := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (eventually_all.2 P.scale_nonzero)
  let ν := fun n : ℕ ↦ n + n₀
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hνT := hν.tendsto_atTop
  have hNZ (j : Fin N) (n : ℕ) : P.scale j (ν n) ≠ 0 :=
    hn₀ (ν n) (by dsimp [ν]; omega) j
  have hAd' (j : Fin N) (q : ℂ) (_ : q ∈ P.attachment j)
      (hpt : Tendsto (fun n ↦ (P.center inner (ν n)-P.center j (ν n))/(P.scale j (ν n) : ℂ)) atTop (𝓝 q))
      (hs : Tendsto (fun n ↦ P.scale inner (ν n)/P.scale j (ν n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (ν n)/P.scale j (ν n)) atTop (𝓝 0) := by
    -- The discarded prefix does not change any of the original limits.
    have hSame : Filter.map ν atTop = atTop := by
      apply le_antisymm hνT
      intro S hS
      obtain ⟨m,hm⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, ν n ∈ S from hS)
      exact eventually_atTop.2 ⟨m+n₀,fun k hk ↦ by
        have he : ν (k-n₀) = k := by dsimp [ν]; omega
        rw [← he]
        exact hm _ (by omega)⟩
    have hpt' : Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) := by
      rw [← hSame,Filter.tendsto_map'_iff]
      exact hpt
    have hs' : Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) := by
      rw [← hSame,Filter.tendsto_map'_iff]
      exact hs
    exact (hAdjacent j q ‹q ∈ P.attachment j› hpt' hs').comp hνT
  have hPositive : g.η/2 < ∫ z in C.domain, JainFirst.boundaryAreaDensity form C.map C.domain z :=
    (half_lt_self g.positive).trans_le
      ((g.universal root C.terminal.payload C.terminal.confined).trans_eq C.terminal.area)
  obtain ⟨B,ρ,hB,hBS,hρ,_,_,hCharge,hη,_⟩ :=
    native_adjacent_comparable_chart_has_growing_residual_charge u (P.strict.comp hν)
      (fun j ↦ P.center j ∘ ν) (fun j ↦ P.scale j ∘ ν) P.domain P.attachment inner
      (fun n ↦ hd (ν n)) hNZ P.domain_closed
      (hInner.comp hνT) (fun j hj ↦ (P.pair inner j hj).refine hν) hAd'
      (c := C.center ∘ ν) (s := C.scale ∘ ν) hRatio (hOffset.comp hνT) (hScale.comp hνT)
      (native_lens_domain_closed C.domain_native) C.exceptional (C.tests.refine hν) C.integrable
      (half_pos g.positive) hPositive
  let ρ' := ν ∘ ρ
  have hρ' : StrictMono ρ' := hν.comp hρ
  let Q' := Q.refineOriginal ρ' hρ'
  let C' := C.refine ρ' hρ'
  exact (FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement
    g Q' (R.refineOriginal ρ' hρ') hMax (oldActual.refineOriginal hρ') root C'
    (newFence.refine ρ') (newShape.refine hρ') (newMap.refine hρ') (newAnchor.refine hρ') (fun _ ↦ closedStrip) tendsto_id hB hBS)
    ⟨g.η/2,hη,hCharge⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal
