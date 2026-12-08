module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonOrdered
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonParentClock
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain

/-! Read the fixed marked values of a whole verified interior radial
chain by genuine physical samples of the original strips. A single
slow diagonal chooses the ray parameters for every vertex; no endpoint
is read by reusing the opposite endpoint's ray. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}

local notation "L" => Complex.equivRealProdCLM
local notation "R2" => (ℝ × ℝ)

/-- The selected inner ray and all the selected outer rays yield
actual horizontal physical strip samples at their own widths, on one
strict diagonal. The limit at every index is precisely its own fixed
packed or ghost mark. Adjacent equalities give an actual neck chain. -/
theorem NativeInteriorOrderedMarkReadout.exists_original_physical_neck_band_chain
    {m : ℕ} (hm : 0 < m) (hσ : StrictMono σ) (s : ℕ → ℝ)
    {c : ℕ → ℂ} {w : Fin (m+1) → ℕ → ℝ} {K : Set M} {x y : M}
    {F : InteriorNeckMiddleIndex m → Finset ℂ}
    (R : NativeInteriorOrderedMarkReadout (selectedBubbleWindowMap u σ s) c w K x y F)
    (hCenter : ∀ᶠ n in atTop, (c n).im ∈ Ioo (0:ℝ) 1)
    (hEdges : ∀ k : Fin m, R.mark k.succ = R.mark k.castSucc) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ StrictMono (σ ∘ κ) ∧
      Nonempty (PhysicalNeckBandChain u (σ ∘ κ) y x) := by
  classical
  let tol (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hTol (k : ℕ) : 0 < tol k := by dsimp [tol]; positivity
  have hTol₀ : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hEnds : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = m at hh
    omega
  let ray (i : Fin (m+1)) (n : ℕ) (t : ℝ) : R2 := L (c n+((w i n*t:ℝ):ℂ))
  have hNear (i : Fin (m+1)) (k : ℕ) : ∃ t : ℝ, ∀ᶠ n in atTop,
      selectedBubbleWindowMap u σ s n (ray i n t) ∈ ball (R.mark i) (tol k) := by
    by_cases hI : i = 0
    · subst i
      obtain ⟨f,_,hF,a,hOn⟩ := R.inner 0 hEnds
      obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop a).and
        (hF.eventually (ball_mem_nhds _ (hTol k)))).exists
      exact ⟨t,(hOn t ht).eventually (isOpen_ball.mem_nhds ht')⟩
    · obtain ⟨f,_,hF,b,hb,hOn⟩ := R.outer i hI
      have hSamples : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) b := Ioo_mem_nhdsGT hb
      obtain ⟨t,ht,ht'⟩ := (hSamples.and (hF.eventually (ball_mem_nhds _ (hTol k)))).exists
      exact ⟨t,(hOn t ht).eventually (isOpen_ball.mem_nhds ht')⟩
  choose t hT using hNear
  have hEach (k : ℕ) : ∀ᶠ n in atTop, ∀ i : Fin (m+1),
      selectedBubbleWindowMap u σ s n (ray i n (t i k)) ∈ ball (R.mark i) (tol k) :=
    eventually_all.2 fun i ↦ hT i k
  obtain ⟨κ,hκ,hK⟩ := extraction_forall_of_eventually hEach
  let sampleFin (i : Fin (m+1)) (n : ℕ) : R2 := ray i (κ n) (t i n)+(s (κ n),0)
  have hNative (i : Fin (m+1)) : ∀ᶠ n in atTop, sampleFin i n ∈ closedStrip := by
    filter_upwards [hκ.tendsto_atTop.eventually hCenter] with n hn
    have hh : (sampleFin i n).2 = (c (κ n)).im := by
      simp [sampleFin,ray,Complex.equivRealProdCLM_apply,Complex.add_im]
    change (sampleFin i n).2 ∈ Icc (0:ℝ) 1
    rw [hh]
    exact Ioo_subset_Icc_self hn
  have hVals (i : Fin (m+1)) : Tendsto (fun n ↦ stripMap (u ((σ ∘ κ) n)).map (sampleFin i n))
      atTop (𝓝 (R.mark i)) := by
    apply Metric.tendsto_nhds.2
    intro e he
    filter_upwards [hTol₀.eventually (Iio_mem_nhds he)] with n hn
    have hClose := mem_ball.1 (hK n i)
    change tol n < e at hn
    change dist (stripMap (u (σ (κ n))).map (ray i (κ n) (t i n)+(s (κ n),0))) (R.mark i) < e
    rw [← selectedBubbleWindowMap_eq]
    exact hClose.trans hn
  let index (j : ℕ) : Fin (m+1) := if hj : j ≤ m then ⟨j,Nat.lt_succ_of_le hj⟩ else 0
  let sample (j : ℕ) := sampleFin (index j)
  have hI0 : index 0 = 0 := by apply Fin.ext; simp [index]
  have hIm : index m = Fin.last m := by apply Fin.ext; simp [index]
  refine ⟨κ,hκ,hσ.comp hκ,⟨⟨m,sample,fun j _ ↦ hNative (index j),?_,?_,?_⟩⟩⟩
  · simpa only [sample,hI0,R.first] using hVals 0
  · simpa only [sample,hIm,R.last] using hVals (Fin.last m)
  · intro j hj
    let i : Fin m := ⟨j,hj⟩
    have hIj : index j = i.castSucc := by apply Fin.ext; simp [index,i,hj.le]
    have hIs : index (j+1) = i.succ := by
      apply Fin.ext
      simp [index,i,Nat.succ_le_of_lt hj]
    have hD := (hVals i.castSucc).dist (hVals i.succ)
    rw [hEdges i,dist_self] at hD
    simpa only [sample,hIj,hIs] using hD

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorOrderedMarkReadout.exists_original_physical_neck_band_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorOrderedMarkReadout.exists_original_physical_neck_band_chain
