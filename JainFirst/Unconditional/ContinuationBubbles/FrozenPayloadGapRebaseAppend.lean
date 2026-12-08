module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingChart

/-! A finite established packing and a newly established chart can use
one original sequence and the same universal gap. The new chart is
charged at its observed original root, while the already terminal
payloads and their original marks are unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N}

theorem packingPair_refine
    {c : Fin N → ℕ → ℂ} {r : Fin N → ℕ → ℝ} {Z : Fin N → Finset ℂ} {i j : Fin N}
    (h : BubbleChartPair c r Z i j) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    BubbleChartPair (fun i ↦ c i ∘ ρ) (fun i ↦ r i ∘ ρ) Z i j := by
  cases h with
  | distant hd => exact .distant (hd.comp hρ.tendsto_atTop)
  | childRight z hz hp hs => exact .childRight z hz (hp.comp hρ.tendsto_atTop) (hs.comp hρ.tendsto_atTop)
  | childLeft z hz hp hs => exact .childLeft z hz (hp.comp hρ.tendsto_atTop) (hs.comp hρ.tendsto_atTop)

/-- A known further common selection composes the original indices and
physical affine sequences, without choosing new attaching points. -/
def PhysicalAffinePacking.refineOriginal (P : PhysicalAffinePacking u δ N)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) : PhysicalAffinePacking u δ N where
  subsequence := P.subsequence ∘ ρ
  strict := P.strict.comp hρ
  center i := P.center i ∘ ρ
  scale i := P.scale i ∘ ρ
  domain := P.domain
  domain_native := P.domain_native
  attachment := P.attachment
  map := P.map
  area_integrable := P.area_integrable
  area_gap := P.area_gap
  scale_nonzero i := hρ.tendsto_atTop.eventually (P.scale_nonzero i)
  pair i j hij := packingPair_refine (P.pair i j hij) hρ
  native_test m i := hρ.tendsto_atTop.eventually (P.native_test m i)
  native_test_area m i := (P.native_test_area m i).comp hρ.tendsto_atTop

/-- The payload and its mark are unchanged by that common selection. -/
def FrozenPayloadPackingOn.refineOriginal (Q : FrozenPayloadPackingOn D' p lo hi K P)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    FrozenPayloadPackingOn D' p lo hi K (P.refineOriginal ρ hρ) :=
  ⟨Q.root,Q.terminal,fun j ↦ (Q.tests j).refine hρ⟩

private theorem payloadDomain_isClosed {S : Set ℂ} (h : S = univ ∨ S = boundaryHalfPlane) :
    IsClosed S := by
  rcases h with rfl | h
  · exact isClosed_univ
  · rw [h]
    exact isClosed_le continuous_const continuous_im

private def transportPayloadChart {i j : ι} {v w : ℂ → M} {S T : Set ℂ}
    (e : i = j) (ev : v = w) (eS : S = T)
    (h : FrozenPayloadOnChart (D' i) (p i) (lo i) (hi i) (K i) v S) :
    FrozenPayloadOnChart (D' j) (p j) (lo j) (hi j) (K j) w T := by
  subst j
  subst w
  subst T
  exact h

private theorem transportPayloadChart_mark {i j : ι} {v w : ℂ → M} {S T : Set ℂ}
    (e : i = j) (ev : v = w) (eS : S = T)
    (h : FrozenPayloadOnChart (D' i) (p i) (lo i) (hi i) (K i) v S) :
    (transportPayloadChart e ev eS h).payload.attachmentValue = h.payload.attachmentValue := by
  subst j
  subst w
  subst T
  rfl

/-- Append an actual new native chart over a previously chosen root on
the very same physical sequence. Its already proved relative-affine
geometry is the only packing input beyond the chart. Existing tests are
retrimmed at the supplied genuine attaching coordinates; all exact old
maps, centres, scales, marks, and the numerical threshold are preserved. -/
theorem FrozenPayloadPackingOn.appendAtRoot
    (Q : FrozenPayloadPackingOn D' p lo hi K P) (g : FrozenPayloadRootGap D' p lo hi K)
    (root : ι) {a : ℕ → ℝ} {A : ℝ}
    (child : NativePhysicalRootChart u P.subsequence a (p root) A)
    (terminal : FrozenPayloadOnChart (D' root) (p root) (lo root) (hi root) (K root)
      child.map child.domain)
    (Z : Fin (N + 1) → Finset ℂ)
    (hPair : let C := Fin.lastCases (fun n ↦ compactRootPhysicalCenter child.edge (a n) (child.center n)) P.center
      let r : Fin (N+1) → ℕ → ℝ := Fin.lastCases (fun n ↦ compactRootSignedScale child.edge (child.dilation n)) P.scale
      ∀ i j, i ≠ j → BubbleChartPair C r Z i j) :
    ∃ (P' : PhysicalAffinePacking u g.η (N + 1))
      (Q' : FrozenPayloadPackingOn D' p lo hi K P'),
      P'.subsequence = P.subsequence ∧ P'.attachment = Z ∧
      (∀ j : Fin N, P'.center j.castSucc = P.center j ∧ P'.scale j.castSucc = P.scale j ∧
        P'.domain j.castSucc = P.domain j ∧ P'.map j.castSucc = P.map j ∧
        Q'.root j.castSucc = Q.root j ∧
        (Q'.terminal j.castSucc).payload.attachmentValue = (Q.terminal j).payload.attachmentValue) ∧
      P'.center (Fin.last N) = (fun n ↦ compactRootPhysicalCenter child.edge (a n) (child.center n)) ∧
      P'.scale (Fin.last N) = (fun n ↦ compactRootSignedScale child.edge (child.dilation n)) ∧
      P'.domain (Fin.last N) = child.domain ∧ P'.map (Fin.last N) = child.map ∧
      Q'.root (Fin.last N) = root ∧
      (Q'.terminal (Fin.last N)).payload.attachmentValue = terminal.payload.attachmentValue := by
  let c : Fin (N+1) → ℕ → ℂ := Fin.lastCases (fun n ↦ compactRootPhysicalCenter child.edge (a n) (child.center n)) P.center
  let r : Fin (N+1) → ℕ → ℝ := Fin.lastCases (fun n ↦ compactRootSignedScale child.edge (child.dilation n)) P.scale
  let S : Fin (N+1) → Set ℂ := Fin.lastCases child.domain P.domain
  let v : Fin (N+1) → ℂ → M := Fin.lastCases child.map P.map
  let site : Fin (N+1) → ι := Fin.lastCases root Q.root
  have hS (j : Fin (N+1)) : S j = univ ∨ S j = boundaryHalfPlane := by
    induction j using Fin.lastCases with
    | last => simpa only [S,Fin.lastCases_last] using child.domain_native
    | cast j => simpa only [S,Fin.lastCases_castSucc] using P.domain_native j
  have hI (j : Fin (N+1)) : IntegrableOn (boundaryAreaDensity form (v j) (S j)) (S j) := by
    induction j using Fin.lastCases with
    | last => simpa only [S,v,Fin.lastCases_last] using child.area_integrable
    | cast j => simpa only [S,v,Fin.lastCases_castSucc] using P.area_integrable j
  have hr (j : Fin (N+1)) : ∀ᶠ n in atTop, r j n ≠ 0 := by
    induction j using Fin.lastCases with
    | last =>
      simp only [r,Fin.lastCases_last]
      exact Eventually.of_forall fun n ↦ abs_pos.1 <| by
        rw [compactRootSignedScale_abs]
        exact abs_pos.2 (child.dilation_pos n).ne'
    | cast j => simpa only [r,Fin.lastCases_castSucc] using P.scale_nonzero j
  let hT : ∀ j : Fin (N+1),
      FrozenPayloadOnChart (D' (site j)) (p (site j)) (lo (site j)) (hi (site j)) (K (site j)) (v j) (S j) :=
    Fin.lastCases
      (transportPayloadChart (i := root) (j := site (Fin.last N))
        (by simp only [site,Fin.lastCases_last])
        (show child.map = v (Fin.last N) by simp only [v,Fin.lastCases_last])
        (show child.domain = S (Fin.last N) by simp only [S,Fin.lastCases_last]) terminal)
      (fun j ↦ transportPayloadChart (i := Q.root j) (j := site j.castSucc)
        (by simp only [site,Fin.lastCases_castSucc])
        (show P.map j = v j.castSucc by simp only [v,Fin.lastCases_castSucc])
        (show P.domain j = S j.castSucc by simp only [S,Fin.lastCases_castSucc]) (Q.terminal j))
  have hTest (j : Fin (N+1)) : NativeCompactFootprintReadback u P.subsequence (c j) (r j) (v j) (S j) := by
    induction j using Fin.lastCases with
    | last => simpa only [c,r,S,v,Fin.lastCases_last] using child.exact_test
    | cast j => simpa only [c,r,S,v,Fin.lastCases_castSucc] using Q.tests j
  let P' : PhysicalAffinePacking u g.η (N+1) :=
    ⟨P.subsequence,P.strict,c,r,S,hS,Z,v,hI,
      (fun j ↦ (g.universal (site j) (hT j).payload (hT j).confined).trans_eq (hT j).area),
      hr,hPair,fun m j ↦ ((hTest j).trimmed (payloadDomain_isClosed (hS j)) (Z j) m).1,
      fun m j ↦ ((hTest j).trimmed (payloadDomain_isClosed (hS j)) (Z j) m).2⟩
  let Q' : FrozenPayloadPackingOn D' p lo hi K P' := ⟨site,hT,hTest⟩
  refine ⟨P',Q',rfl,rfl,fun j ↦ ?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [P',Q',c,r,S,v,site,Fin.lastCases_castSucc,true_and,hT,transportPayloadChart_mark]
  · simp only [P',c,Fin.lastCases_last]
  · simp only [P',r,Fin.lastCases_last]
  · simp only [P',S,Fin.lastCases_last]
  · simp only [P',v,Fin.lastCases_last]
  · simp only [Q',site,Fin.lastCases_last]
  · simp only [Q',hT,Fin.lastCases_last,transportPayloadChart_mark]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.refineOriginal

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.appendAtRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.appendAtRoot
