module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestClearance
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestNearestLens
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal

/-! Real attachment clearance for original physical forests.

The clearance proof uses only native source geometry and nearest ancestry.
Its conclusion applies to both compact and moving target families. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual nearest signed parent determines the child's positive
clearance scale and its decay relative to every represented ancestor.
Only a discarded finite prefix is changed to make this width positive. -/
theorem native_actual_real_parent_clearance
    {D : ContinuationData form} {lower upper : ChordInterval → Set M} {i o : C(ChordInterval,M)}
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ δ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀} {P : PhysicalAffinePacking u δ N}
    {Q : FrozenPayloadPackingTrimmed D' p lo hi K' P}
    {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {inner parent : Fin N} {top : Bool}
    (hPlane : (hActual.shapes.shape inner).edge = none)
    (hEdge : (hActual.shapes.shape parent).edge = some top)
    (hParent : immediateNativeAncestor P inner parent) {z : ℂ} (hz : z.im = 0)
    (hRelative : Tendsto (fun n ↦ (P.center inner n-P.center parent n)/(P.scale parent n : ℂ))
      atTop (𝓝 z)) :
    ∃ (c : ℕ → ℂ) (d : ℕ → ℝ),
      P.center inner = (fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) + c n) ∧
      Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) ∧
      (p (Q.root inner)).2 = (if top then 1 else 0) ∧
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) ∧
      Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/P.scale parent n) atTop (𝓝 0) ∧
      (∀ j q, q ∈ P.attachment j →
        Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
        Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
        Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0)) := by
  let c (n : ℕ) := P.center inner n - (a (level (Q.root inner)) (R.select n) : ℂ)
  let d₀ (n : ℕ) := cylindricalSphereClearance top (P.center inner n)
  let d (n : ℕ) := if 0 < d₀ n then d₀ n else 1
  obtain ⟨hPos,hZero,hIn,hOut⟩ :=
    native_real_attachment_has_clearance_scale ((hActual.shapes.shape inner).planeClearance hPlane)
      (hActual.shapes.shape parent) hEdge hRelative hz (P.scale_nonzero inner)
      (hActual.shapes.anchors.anchor parent).2
  have hdEq : d =ᶠ[atTop] d₀ := hPos.mono fun n hn ↦ by
    change 0 < d₀ n at hn
    simp [d,hn]
  have hdPos (n : ℕ) : 0 < d n := by
    by_cases h : 0 < d₀ n <;> simp [d,h]
  have hC : P.center inner =
      (fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) + c n) := by
    funext n
    dsimp [c]
    abel
  have hReal (n : ℕ) : cylindricalSphereClearance top (c n) = d₀ n := by
    cases top <;> simp [c,d₀,cylindricalSphereClearance,Complex.sub_im]
  have hIm : Tendsto (fun n ↦ (c n).im) atTop (𝓝 (p (Q.root inner)).2) := by
    simpa only [c,Function.comp_def,Complex.equivRealProdCLM_symm_apply_im] using
      (Complex.continuous_im.tendsto (LInv (p (Q.root inner)))).comp
        (hActual.shapes.anchors.anchor inner).1
  have hSide : (p (Q.root inner)).2 = (if top then 1 else 0) := by
    have hClear : Tendsto (fun n ↦ cylindricalSphereClearance top (c n)) atTop (𝓝 0) :=
      hZero.congr fun n ↦ (hReal n).symm
    cases top
    · simp only [Bool.false_eq_true,ite_false,cylindricalSphereClearance] at hClear ⊢
      exact tendsto_nhds_unique hIm hClear
    · simp only [ite_true,cylindricalSphereClearance] at hClear ⊢
      have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := tendsto_nhds_unique (hOne.sub hIm) hClear
      linarith
  have hIn' : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine hIn.congr' ?_
    filter_upwards [hdEq] with n hn
    change |P.scale inner n|/d₀ n = |P.scale inner n/d n|
    rw [abs_div,abs_of_pos (hdPos n),hn]
  have hOut' : Tendsto (fun n ↦ d n/P.scale parent n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine hOut.congr' ?_
    filter_upwards [hdEq] with n hn
    change d₀ n/|P.scale parent n| = |d n/P.scale parent n|
    rw [abs_div,abs_of_pos (hdPos n),hn]
  exact ⟨c,d,hC,(hActual.shapes.anchors.anchor inner).1,hSide,hdPos,hZero.congr' hdEq.symm,
    hdEq.mono fun n hn ↦ hn.trans (hReal n).symm,hIn',hOut',
    fun j q hq hP hR ↦ hParent.lens_below_all hOut' j ⟨q,hq,hP,hR⟩⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_actual_real_parent_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_actual_real_parent_clearance
