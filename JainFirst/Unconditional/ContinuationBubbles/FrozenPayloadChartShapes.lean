module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdges

/-! Store the actual native two-sided source clearance or literal
signed boundary edge, not just an incoming source fence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- A native physical chart keeps its exact branch. For a real-edge
chart the signed affine map is into the appropriate side of the
original horizontal edge, not merely eventually close to that edge. -/
structure NativePhysicalChartShape (c : ℕ → ℂ) (r : ℕ → ℝ) (S : Set ℂ) where
  edge : Option Bool
  domain_eq : S = compactRootDomain edge
  planeClearance : edge = none → NativePlaneClearance c r
  literalEdge : ∀ top, edge = some top → NativeLiteralEdge c top
  signedEdge : ∀ top, edge = some top → ∀ᶠ n in atTop, if top then r n < 0 else 0 < r n

def NativePhysicalChartShape.refine {c : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ}
    (h : NativePhysicalChartShape c r S) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NativePhysicalChartShape (c ∘ ρ) (r ∘ ρ) S where
  edge := h.edge
  domain_eq := h.domain_eq
  planeClearance := fun he ↦ ⟨(h.planeClearance he).1.comp hρ.tendsto_atTop,
    (h.planeClearance he).2.comp hρ.tendsto_atTop⟩
  literalEdge := fun top he ↦ hρ.tendsto_atTop.eventually (h.literalEdge top he)
  signedEdge := fun top he ↦ hρ.tendsto_atTop.eventually (h.signedEdge top he)

/-- Preserving the true signed edge also preserves the literal direction
toward the interior. No one-way fencing implication is used here. -/
def native_fixed_signed_edge_shape (top : Bool) {a : ℕ → ℝ} {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) :
    NativePhysicalChartShape (fun n ↦ compactRootPhysicalCenter (some top) (a n) (c n))
      (fun n ↦ compactRootSignedScale (some top) (ε n)) boundaryHalfPlane := by
  refine ⟨some top,rfl,(fun h ↦ by cases h),?_,?_⟩
  · intro b hb
    cases Option.some.inj hb
    refine Eventually.of_forall fun n ↦ ?_
    cases top <;> simp [compactRootPhysicalCenter,compactRootLocalAnchor,descendantBoundaryAnchor]
  · intro b hb
    cases Option.some.inj hb
    refine Eventually.of_forall fun n ↦ ?_
    cases top <;> simpa [compactRootSignedScale] using hε n

/-- Independent source readback: once both good compact tests at large
opposite heights fit into the original strip, its normalized lower
and upper edges diverge. A finite collapsed set does not matter. -/
theorem native_plane_clearance_of_trimmed_containment
    (c : ℕ → ℂ) (r : ℕ → ℝ) (Z : Finset ℂ)
    (hNonzero : ∀ᶠ n in atTop, r n ≠ 0)
    (hTest : ∀ A : Set ℂ, IsCompact A → A ⊆ (univ : Set ℂ) \ (Z : Set ℂ) →
      ∀ᶠ n in atTop, physicalBubbleFootprint (c n) (r n) A ⊆ closedStrip) :
    NativePlaneClearance c r := by
  have hEnough (B : ℝ) : ∀ᶠ n in atTop, B ≤ (c n).im / |r n| ∧
      B ≤ (1 - (c n).im) / |r n| := by
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.1 (Z.finite_toSet.isBounded)
    let H := max (max M B) 0 + 1
    have hH : 0 < H := by dsimp [H]; linarith [le_max_right (max M B) (0 : ℝ)]
    have hMH : M < H := by
      dsimp [H]
      linarith [le_max_left M B,le_max_left (max M B) (0 : ℝ)]
    have hBH : B ≤ H := by
      dsimp [H]
      linarith [le_max_right M B,le_max_left (max M B) (0 : ℝ)]
    let zPlus : ℂ := ⟨0,H⟩
    let zMinus : ℂ := ⟨0,-H⟩
    have hGoodPlus : ({zPlus} : Set ℂ) ⊆ univ \ (Z : Set ℂ) := by
      intro z hz
      rcases Set.mem_singleton_iff.1 hz with rfl
      refine ⟨mem_univ _,fun h ↦ ?_⟩
      have hr := (Complex.abs_im_le_norm zPlus).trans (hM _ h)
      change |H| ≤ M at hr
      rw [abs_of_pos hH] at hr
      linarith
    have hGoodMinus : ({zMinus} : Set ℂ) ⊆ univ \ (Z : Set ℂ) := by
      intro z hz
      rcases Set.mem_singleton_iff.1 hz with rfl
      refine ⟨mem_univ _,fun h ↦ ?_⟩
      have hr := (Complex.abs_im_le_norm zMinus).trans (hM _ h)
      change |-H| ≤ M at hr
      rw [abs_neg,abs_of_pos hH] at hr
      linarith
    filter_upwards [hTest _ isCompact_singleton hGoodPlus, hTest _ isCompact_singleton hGoodMinus,hNonzero] with n hp hm hN
    have hp' := hp (show L (c n + (r n : ℂ) * zPlus) ∈
        physicalBubbleFootprint (c n) (r n) {zPlus} from ⟨_,⟨zPlus,by simp,rfl⟩,rfl⟩)
    have hm' := hm (show L (c n + (r n : ℂ) * zMinus) ∈
        physicalBubbleFootprint (c n) (r n) {zMinus} from ⟨_,⟨zMinus,by simp,rfl⟩,rfl⟩)
    change (c n + (r n : ℂ) * zPlus).im ∈ Icc 0 1 at hp'
    change (c n + (r n : ℂ) * zMinus).im ∈ Icc 0 1 at hm'
    have hp'' : (c n).im + r n * H ∈ Icc 0 1 := by
      simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,zPlus] using hp'
    have hm'' : (c n).im + r n * -H ∈ Icc 0 1 := by
      simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,zMinus] using hm'
    have hrabs : 0 < |r n| := abs_pos.2 hN
    have hBoth : H * |r n| ≤ (c n).im ∧ H * |r n| ≤ 1 - (c n).im := by
      obtain hn | hn := le_total (r n) 0
      · rw [abs_of_nonpos hn]
        exact ⟨by linarith [hp''.1], by linarith [hm''.2]⟩
      · rw [abs_of_nonneg hn]
        exact ⟨by linarith [hm''.1], by linarith [hp''.2]⟩
    exact ⟨hBH.trans ((le_div_iff₀ hrabs).2 hBoth.1),hBH.trans ((le_div_iff₀ hrabs).2 hBoth.2)⟩
  exact ⟨Filter.tendsto_atTop.2 (fun B ↦ (hEnough B).mono fun _ h ↦ h.1),
    Filter.tendsto_atTop.2 (fun B ↦ (hEnough B).mono fun _ h ↦ h.2)⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ} {Z : Finset ℂ}

/-- A plane chart is certified using the exact native compact tests of
the same curve and centre; a boundary chart requires its true sign. -/
def NativeTrimmedFootprintReadback.planeShape
    (h : NativeTrimmedFootprintReadback u σ c r v (univ : Set ℂ) Z)
    (hR : ∀ᶠ n in atTop, r n ≠ 0) :
    NativePhysicalChartShape c r univ :=
  ⟨none,rfl,fun _ ↦ native_plane_clearance_of_trimmed_containment c r Z hR
    (fun A hA hAS ↦ (h A hA hAS).1),(fun _ h ↦ by cases h),(fun _ h ↦ by cases h)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_plane_clearance_of_trimmed_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_plane_clearance_of_trimmed_containment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_fixed_signed_edge_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_fixed_signed_edge_shape

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refineOriginal
