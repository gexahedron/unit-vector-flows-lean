module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootFences
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualMixed

/-! The projected signed tests are literal original physical footprints,
with the retained clock added once. Genuine signed roots have zero
projection drift. At a sphere touching a coarse edge the only drift is
the actual signed physical clearance. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- Projection of the actual physical complex centre to the signed
frame of its original root. The horizontal level shift is undone to
read the local chart, and restored exactly once. -/
def originalMovingRootProjectedCentre
    (top : Bool) (q : R2) (shift : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  LInv (boundarySourceAffine top q (compactSignedNeckCenter top q (c n-(shift n:ℂ)))) + (shift n:ℂ)

theorem original_moving_root_projected_centre_eq_comparable
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0)
    (shift : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) :
    originalMovingRootProjectedCentre top q shift c n =
      cylindricalComparableCentre top shift (fun n ↦ c n-(shift n:ℂ)) n := by
  have he := native_root_level_signed_ray_eq_boundarySourceAffine top q hq (c n-(shift n:ℂ)) 0
  simp only [neg_zero,ite_self,Complex.ofReal_zero,add_zero] at he
  rw [originalMovingRootProjectedCentre,← he,Complex.equivRealProdCLM.symm_apply_apply]
  cases top <;> simp [cylindricalComparableCentre,compactRootLocalAnchor,
    descendantBoundaryAnchor,add_comm]

/-- At every width whose scale relative to clearance has a finite
limit, the only normalized shift is the old physical clearance,
with its correct signed boundary value. -/
theorem original_moving_root_projected_centre_drift
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0)
    (shift : ℕ → ℝ) (c : ℕ → ℂ) {clear d : ℕ → ℝ} {β : ℝ}
    (hClearPos : ∀ n, 0 < clear n)
    (hClear : ∀ᶠ n in atTop, clear n = cylindricalSphereClearance top (c n))
    (hRatio : Tendsto (fun n ↦ clear n/d n) atTop (𝓝 β)) :
    Tendsto (fun n ↦ (originalMovingRootProjectedCentre top q shift c n-c n)/(d n:ℂ))
      atTop (𝓝 ((if top then Complex.I else -Complex.I) * (β : ℂ))) := by
  let c₀ (n : ℕ) := c n - (shift n:ℂ)
  have hc : ∀ n, (shift n : ℂ)+c₀ n = c n := fun n ↦ by
    rw [add_comm]
    exact sub_add_cancel _ _
  have hClear₀ : ∀ᶠ n in atTop, clear n = cylindricalSphereClearance top (c₀ n) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa only [cylindricalSphereClearance,c₀,Complex.sub_im,
      Complex.ofReal_im,sub_zero] using hn
  have hRaw := cylindrical_comparable_disc_offset top shift hClearPos hClear₀
  have hC : Tendsto (fun n ↦ (clear n : ℂ)/(d n : ℂ)) atTop (𝓝 (β : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto β).comp hRatio
  refine (hRaw.mul hC).congr fun n ↦ ?_
  rw [original_moving_root_projected_centre_eq_comparable top q hq,← hc n]
  rw [div_mul_div_comm,mul_comm (clear n:ℂ) (d n:ℂ),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 (hClearPos n).ne')]

/-- The actual signed window lifted through its original level shift is
the exact projected physical footprint for any compact test, not only
for a chosen probe ring. -/
theorem original_moving_root_signed_lens_footprint_eq
    (top : Bool) (q : R2) (shift : ℕ → ℝ) (c : ℕ → ℂ)
    (n : ℕ) (d : ℝ) (T : Set ℂ) :
    originalNeckProbeFootprint (boundarySourceAffine top q) (shift n)
      (planeRescale (compactSignedNeckCenter top q (c n - (shift n:ℂ))) d '' T) =
    physicalBubbleFootprint (originalMovingRootProjectedCentre top q shift c n)
      (if top then -d else d) T := by
  unfold originalNeckProbeFootprint physicalBubbleFootprint affineFootprint
  simp only [image_image]
  apply congrArg (fun h : ℂ → R2 ↦ h '' T)
  funext z
  have h := congrFun (boundarySourceAffine_comp_planeRescale top q
    (compactSignedNeckCenter top q (c n - (shift n:ℂ))) d) z
  simp only [Function.comp_apply] at h
  have hs : L (shift n:ℂ) = (shift n,0) := by
    ext <;> simp [Complex.equivRealProdCLM_apply]
  rw [h,← hs,← map_add]
  apply congrArg L
  simp only [originalMovingRootProjectedCentre,planeRescale,Complex.real_smul]
  abel

section Packed

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The actual signed old-core test result in the retained root clock,
ready for the native selected half-plane extractor. The only required
normalized displacement is that of the literal projection to the edge. -/
theorem PhysicalAffinePacking.exists_original_moving_root_signed_clock_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (top : Bool) (q : R2) (shift : ℕ → ℝ)
    {A : Type} [Fintype A] (d : A → ℕ → ℝ) (hd : ∀ i n, 0 < d i n)
    (hInner : ∀ i, Tendsto (fun n ↦ P.scale inner n/d i n) atTop (𝓝 0)) (ℓ : A → ℂ)
    (hDrift : ∀ i, Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) n-P.center inner n)/
        (d i n:ℂ)) atTop (𝓝 (ℓ i))) :
    let b := fun n ↦ compactSignedNeckCenter top q (P.center inner n - (shift n:ℂ))
    ∃ (τ : ℕ → ℕ) (F₀ F : A → Finset ℂ), StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ i, (0 : ℂ) ∈ F₀ i) ∧ (∀ i, (F i : Set ℂ) ⊆ boundaryHalfPlane) ∧ (∀ i, (0 : ℂ) ∈ F i) ∧
      (∀ i z, z ∈ boundaryHalfPlane → z ∉ F i → compactBoundaryPhysicalOffset top z+ℓ i ∉ F₀ i) ∧
      (∀ i T, IsCompact T → Disjoint T (F₀ i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      ∀ i T, IsCompact T → T ⊆ boundaryHalfPlane \ (F i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ n))
          (planeRescale (b (τ n)) (d i (τ n)) '' T))
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  obtain ⟨τ,F₀,F,hτ,hστ,hF₀,hF,hF0,hSite,hOld,hAvoid⟩ :=
    P.exists_original_moving_root_projected_signed_fences inner hRoot top d hd hInner
      (originalMovingRootProjectedCentre top q shift (P.center inner)) ℓ hDrift
  refine ⟨τ,F₀,F,hτ,hστ,hF₀,hF,hF0,hSite,hOld,?_⟩
  intro i T hT hTF m
  filter_upwards [hAvoid i T hT hTF m] with n hn
  rw [original_moving_root_signed_lens_footprint_eq top q shift (P.center inner)]
  exact hn

/-- For a signed first disc the projected and retained physical centres
agree eventually, so *every* original tested width uses zero drift. -/
theorem PhysicalAffinePacking.original_moving_signed_root_projected_drift_zero
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (top : Bool) (hEdge : hShape.edge = some top) (q : R2) (hq : q.2 = if top then 1 else 0)
    (shift : ℕ → ℝ) (d : ℕ → ℝ) :
    Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) n-P.center inner n)/
        (d n:ℂ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [native_original_root_boundary_center_eq shift hShape hEdge hq] with n hn
  unfold originalMovingRootProjectedCentre
  rw [hn,sub_self,zero_div]

end Packed

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_root_projected_centre_eq_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_root_projected_centre_eq_comparable

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_root_projected_centre_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_root_projected_centre_drift

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_root_signed_lens_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_root_signed_lens_footprint_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_signed_clock_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_signed_clock_fences

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_signed_root_projected_drift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_signed_root_projected_drift_zero
