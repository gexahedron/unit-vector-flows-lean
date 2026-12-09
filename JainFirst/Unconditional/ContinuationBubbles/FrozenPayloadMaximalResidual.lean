module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualSmall
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeat

/-! Residual charge on an actual new compact no-collapse test forces a
genuinely new physical chart. The relative pairs and off-attachment
smallness are read from its exact trimmed tests and from the old native
packing, rather than assumed. This is conditional on actual analytic
extraction of the charged terminal chart with its signed source fence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

private theorem closed_native_chart_domain {S : Set ℂ} (h : S = univ ∨ S = boundaryHalfPlane) :
    IsClosed S := by
  rcases h with rfl | h
  · exact isClosed_univ
  · rw [h]
    exact isClosed_le continuous_const continuous_im

private def lastToOption (N : ℕ) : Fin (N+1) → Option (Fin N) :=
  Fin.lastCases none some

private theorem lastToOption_injective (N : ℕ) : Injective (lastToOption N) := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => intro _; rfl
    | cast j => simp [lastToOption,Fin.lastCases_last,Fin.lastCases_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [lastToOption,Fin.lastCases_last,Fin.lastCases_castSucc]
    | cast j => simp [lastToOption,Fin.lastCases_castSucc,Fin.castSucc_inj]

private theorem packed_pair_reindex
    {α β : Type} {c : α → ℕ → ℂ} {r : α → ℕ → ℝ} {Z : α → Finset ℂ}
    (f : β → α) {i j : β} (h : BubbleChartPair c r Z (f i) (f j)) :
    BubbleChartPair (c ∘ f) (r ∘ f) (Z ∘ f) i j := by
  rcases h with hd | ⟨q,hq,hp,hs⟩ | ⟨q,hq,hp,hs⟩
  · exact .distant hd
  · exact .childRight q hq hp hs
  · exact .childLeft q hq hp hs

/-- An actual positively charged residual compact test is enough to
insert its chart into the old affine packing after one common original
refinement. The true old and new source domains and punctures are
unchanged, including the exact signed edge. -/
theorem exists_original_insertion_of_residual_compact_test
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (residual : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hAvoids : ∀ᶠ n in atTop, Disjoint
      (⋃ i, physicalBubbleFootprint (P.center i n) (P.scale i n)
        (trimmedBubbleDomain (P.domain i) (P.attachment i) (m n))) (residual n))
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ))
    {ηres : ℝ} (hηres : 0 < ηres)
    (hCharge : ∀ᶠ n in atTop, ηres ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ residual n,
      continuationDensity D (u (P.subsequence n)).map z) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ i j, i ≠ j → BubbleChartPair
        (Fin.lastCases (C.center ∘ ρ) (fun j ↦ P.center j ∘ ρ))
        (Fin.lastCases (C.scale ∘ ρ) (fun j ↦ P.scale j ∘ ρ))
        (Fin.lastCases C.exceptional P.attachment) i j := by
  classical
  have hNZ : ∀ᶠ n in atTop, (∀ i, P.scale i n ≠ 0) ∧ C.scale n ≠ 0 :=
    (eventually_all.2 P.scale_nonzero).and C.scale_nonzero
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hNZ
  let ν := fun n : ℕ ↦ n + n₀
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  let Iₙ := Option (Fin N)
  let c (k : Iₙ) : ℕ → ℂ := k.elim C.center P.center ∘ ν
  let r (k : Iₙ) : ℕ → ℝ := k.elim C.scale P.scale ∘ ν
  let S (k : Iₙ) : Set ℂ := k.elim C.domain P.domain
  let v (k : Iₙ) : ℂ → M := k.elim C.map P.map
  let Z (k : Iₙ) : Finset ℂ := k.elim C.exceptional P.attachment
  let σ := P.subsequence ∘ ν
  let Sreg (k : Iₙ) : Set ℂ := S k \ (Z k : Set ℂ)
  have hνge (n : ℕ) : n₀ ≤ ν n := by dsimp [ν]; omega
  have hR (k : Iₙ) (n : ℕ) : r k n ≠ 0 := by
    cases k with
    | none => exact (hn₀ (ν n) (hνge n)).2
    | some j => exact (hn₀ (ν n) (hνge n)).1 j
  have hF (k : Iₙ) : NativeAffineSourceFence (c k) (r k) (S k) := by
    cases k with
    | none => exact newFence.refine ν
    | some i => exact (oldFence i).refine ν
  have hDom (k : Iₙ) : S k = univ ∨ S k = boundaryHalfPlane := by
    cases k with
    | none => exact C.domain_native
    | some i => exact P.domain_native i
  have hInt (k : Iₙ) : IntegrableOn (boundaryAreaDensity form (v k) (S k)) (S k) := by
    cases k with
    | none => exact C.integrable
    | some i => exact P.area_integrable i
  have hTests (k : Iₙ) : NativeTrimmedFootprintReadback u σ (c k) (r k) (v k) (S k) (Z k) := by
    cases k with
    | none => exact C.tests.refine hν
    | some i => exact (Q.tests i).refine hν
  have hReg (k : Iₙ) : NativeCompactFootprintReadback u σ (c k) (r k) (v k) (Sreg k) :=
    (hTests k).on_regular_domain
  have hOld (i j : Fin N) (hij : i ≠ j) : BubbleChartPair c r Z (some i) (some j) := by
    rcases (P.pair i j hij).refine hν with hd | ⟨q,hq,hp,hs⟩ | ⟨q,hq,hp,hs⟩
    · exact .distant hd
    · exact .childRight q hq hp hs
    · exact .childLeft q hq hp hs
  have hA (k : Iₙ) : g.η ≤ ∫ z in S k, boundaryAreaDensity form (v k) (S k) z := by
    cases k with
    | none => exact (g.universal root C.terminal.payload C.terminal.confined).trans_eq C.terminal.area
    | some i => exact P.area_gap i
  have hPrice : ∀ k : Iₙ, ∃ A : Set ℂ, IsCompact A ∧ A ⊆ Sreg k ∧
      g.η/2 < ∫ z in A, boundaryAreaDensity form (v k) (Sreg k) z := by
    intro k
    have hClose := closed_native_chart_domain (hDom k)
    have hLim := tendsto_integral_trimmedBubbleDomain hClose (Z k) (hInt k)
    obtain ⟨m,hm⟩ := (hLim.eventually (lt_mem_nhds ((half_lt_self g.positive).trans_le (hA k)))).exists
    let A := trimmedBubbleDomain (S k) (Z k) m
    have hSub : A ⊆ Sreg k := fun z hz ↦
      ⟨hz.1.1,fun hZ ↦ hz.2 (self_subset_thickening (by positivity) _ hZ)⟩
    refine ⟨A,trimmedBubbleDomain_isCompact hClose (Z k) m,hSub,?_⟩
    rw [setIntegral_congr_fun (trimmedBubbleDomain_isCompact hClose (Z k) m).measurableSet
      (fun z hz ↦ boundaryAreaDensity_sdiff_finite_eq (Z := Z k) (hSub hz))]
    exact hm
  choose A hAcomp hAS hAPrice using hPrice
  have hSmall (k : Iₙ) (q : ℂ) (hq : q ∉ Z k) :=
    (hTests k).eventually_small_ball_mass (hR k) (closed_native_chart_domain (hDom k))
      (hF k) (hInt k) (half_pos g.positive) q hq
  have hAvoid (i : Fin N) (A : Set ℂ) (hA : IsCompact A)
      (hAS : A ⊆ interior (S (some i)) \ (Z (some i) : Set ℂ)) :
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c (some i) n) (r (some i) n) A) (residual (ν n)) :=
    hν.tendsto_atTop.eventually (old_compact_test_avoided_by_growing_native_residual
      P.center P.scale P.domain P.attachment hm residual hAvoids i hA hAS)
  have hBInt : IntegrableOn (boundaryAreaDensity form (v none) (Sreg none)) B := by
    apply ((hInt none).mono_set (hBS.trans sdiff_subset)).congr
    exact (ae_restrict_of_forall_mem hB.measurableSet
      (fun z hz ↦ (boundaryAreaDensity_sdiff_finite_eq (Z := Z none) (hBS hz)).symm))
  have hNR : NativeAffineChartNonrepetition c r :=
    native_affine_nonrepetition_of_original_residual_charge u σ c r hR
      (Option.elim' (Sreg none) (fun i ↦ S (some i))) (fun i ↦ Z (some i))
      (fun i ↦ hDom (some i)) (fun i ↦ hF (some i))
      (residual ∘ ν) hAvoid (hReg none) hB hBS hBInt hηres (hν.tendsto_atTop.eventually hCharge)
  obtain ⟨τ,hτ,_,hPair,_,_,_⟩ :=
    native_new_neck_chart_common_finite_refinement u (P.strict.comp hν)
      c r Z v Sreg A hR hOld hNR hReg hAcomp hAS (half_pos g.positive) hAPrice hSmall
      (fun _ _ ↦ True.intro)
  let ρ := ν ∘ τ
  have hρ : StrictMono ρ := hν.comp hτ
  let C' := C.refine ρ hρ
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C.exceptional P.attachment
  have hPair' (i j : Fin (N+1)) (hij : i ≠ j) :
      BubbleChartPair (Fin.lastCases C'.center (fun j ↦ P.center j ∘ ρ))
        (Fin.lastCases C'.scale (fun j ↦ P.scale j ∘ ρ)) Z' i j := by
    let f := lastToOption N
    have he : f i ≠ f j := fun h ↦ hij (lastToOption_injective N h)
    have h₁ : (fun k ↦ c k ∘ τ) ∘ f = Fin.lastCases C'.center (fun j ↦ P.center j ∘ ρ) := by
      funext k
      induction k using Fin.lastCases with
      | last => simp only [f,lastToOption,Function.comp_apply,Fin.lastCases_last] ; rfl
      | cast k => simp only [f,lastToOption,Function.comp_apply,Fin.lastCases_castSucc] ; rfl
    have h₂ : (fun k ↦ r k ∘ τ) ∘ f = Fin.lastCases C'.scale (fun j ↦ P.scale j ∘ ρ) := by
      funext k
      induction k using Fin.lastCases with
      | last => simp only [f,lastToOption,Function.comp_apply,Fin.lastCases_last] ; rfl
      | cast k => simp only [f,lastToOption,Function.comp_apply,Fin.lastCases_castSucc] ; rfl
    have h₃ : Z ∘ f = Z' := by
      funext k
      induction k using Fin.lastCases with
      | last => simp only [f,lastToOption,Function.comp_apply,Z',Fin.lastCases_last] ; rfl
      | cast k => simp only [f,lastToOption,Function.comp_apply,Z',Fin.lastCases_castSucc] ; rfl
    rw [← h₁,← h₂,← h₃]
    exact packed_pair_reindex f (hPair (f i) (f j) he)
  exact ⟨ρ,hρ,hPair'⟩

/-- Maximality rules out a sustained positive original residual charge
on a compact test of a genuinely extracted trimmed terminal chart.
There is no premise assigning all relative source pairs or an off-Z
mass bound. Old charts supply their canonical trimmed tests, and
the literal signed source fences supply the behavior off the domains. -/
theorem FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_compact_test
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadTrimmedPackingCardMaximal Q₀ g N)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (residual : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hAvoids : ∀ᶠ n in atTop, Disjoint
      (⋃ i, physicalBubbleFootprint (P.center i n) (P.scale i n)
        (trimmedBubbleDomain (P.domain i) (P.attachment i) (m n))) (residual n))
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ))
    {ηres : ℝ} (hηres : 0 < ηres)
    (hCharge : ∀ᶠ n in atTop, ηres ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ residual n,
      continuationDensity D (u (P.subsequence n)).map z) :
    False := by
  obtain ⟨ρ,hρ,hPair⟩ := exists_original_insertion_of_residual_compact_test
    g Q oldFence root C newFence residual hm hAvoids hB hBS hηres hCharge
  let C' := C.refine ρ hρ
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C.exceptional P.attachment
  exact FrozenPayloadTrimmedPackingCardMaximal.no_insert_on_original_refinement
    g Q R hMax ρ hρ root C' Z'
    (fun j ↦ by rw [show Z' j.castSucc = P.attachment j from Fin.lastCases_castSucc ..])
    (by change C.exceptional ⊆ Z' (Fin.last N); rw [show Z' (Fin.last N) = C.exceptional from Fin.lastCases_last ..]) hPair

/-- Actual complement of the old native packed trim tests in an
original source region. Disjointness from the old good tests then
comes from the packing, not an analytic assumption about a residual. -/
def nativeComplementOfGrowingPackingTests {δ : ℝ}
    (P : PhysicalAffinePacking u δ N) (m : ℕ → ℕ) (U : ℕ → Set R2) (n : ℕ) : Set R2 :=
  U n \ ⋃ i, physicalBubbleFootprint (P.center i n) (P.scale i n)
    (trimmedBubbleDomain (P.domain i) (P.attachment i) (m n))

theorem FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_on_native_complement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadTrimmedPackingCardMaximal Q₀ g N)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (U : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ)) :
    ¬ ∃ η > 0, ∀ᶠ n in atTop, η ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ nativeComplementOfGrowingPackingTests P m U n,
      continuationDensity D (u (P.subsequence n)).map z := by
  rintro ⟨η,hη,hCharge⟩
  exact FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_compact_test
    g Q R hMax oldFence root C newFence (nativeComplementOfGrowingPackingTests P m U) hm
    (Eventually.of_forall fun _ ↦ Set.disjoint_sdiff_right) hB hBS hη hCharge

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_compact_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_compact_test


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_on_native_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_positive_residual_on_native_complement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_original_insertion_of_residual_compact_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_original_insertion_of_residual_compact_test
