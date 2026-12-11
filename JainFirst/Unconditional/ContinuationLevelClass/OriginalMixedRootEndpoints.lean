module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootClearance
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedEndpoints
import all JainFirst.StripCompactnessRescaling

/-! A true boundary-level sphere retains its actual clearance width,
signed endpoint rays and the same filled-level outer annulus. The latter
also controls probes comparable to or above the selected outer width. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- In the actual normalized chart at a coarse boundary root, the
bubble is a sphere, its original positive height is strictly larger
than its own width, and the original filled-level ray can be sampled
at a vanishing width strictly larger than that height. Neither
moving the old centre nor extending convergence through a puncture
is used. The output is geometry and a true ray, not no-neck matching. -/
theorem NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_annulus_cut
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {e : ℕ → ℝ} {S : Set ℂ}
    (hAnchor : NativeAffineRootAnchor a c e p)
    (hShape : NativePhysicalChartShape c e S) (hPlane : hShape.edge = none)
    (he : ∀ᶠ n in atTop, e n ≠ 0) :
    let b := fun n ↦ compactSignedNeckCenter top p (c n - (a n : ℂ))
    ∃ (τ : ℕ → ℕ) (d ρ hole : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < d n) ∧ (∀ n, 0 < ρ n) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c (τ n))) ∧
      Tendsto (fun n ↦ |e (τ n)| / d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n / ρ n) atTop (𝓝 0) ∧
      Tendsto (b ∘ τ) atTop (𝓝 0) ∧ (∀ n, (b (τ n)).im = 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)-(a (τ n):ℂ)) (LInv p)/ρ n) atTop (𝓝 0) ∧
      (∀ n,0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n/ρ n) atTop (𝓝 0) ∧
      w p ∈ K ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ) n
          (boundarySourceAffine top p (b (τ n) + (ρ n*t : ℝ)))) atTop (𝓝 (w p))) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv p)) →
        (∀ᶠ n in atTop,L (z n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,hole (ν n) ≤ dist (z n) (LInv p)) →
        Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
          (L (z n)+(a (τ (ν n)),0))) atTop (𝓝 (w p)) := by
  obtain ⟨d,hd,hd₀,hLiteral,hRatio⟩ :=
    native_boundary_root_sphere_has_clearance_scale hAnchor hEdge (hShape.planeClearance hPlane) he
  let c₀ (n : ℕ) := c n - (a n : ℂ)
  have hc₀S : ∀ᶠ n in atTop, c₀ n ∈ complexStrip :=
    hShape.eventually_local_center_in_strip a he
  obtain ⟨τ,ρ,hole,hτ,hστ,hρ,hρ₀,hHole,hHole₀,hHoleRatio,_hShift,hB,hReal,
    hCentre,hClearance,hD,hK,hRay,hOuter⟩ :=
    hW.exists_filled_root_level_boundary_outer_neck_annulus hFilled hp top hEdge hAnchor.1 hc₀S
      (fun _ : Unit ↦ d) (fun _ ↦ hd₀)
  have hD' : Tendsto (fun n ↦ d (τ n)/ρ n) atTop (𝓝 0) := by
    refine (hD ()).congr fun n ↦ ?_
    exact congrArg (fun x : ℝ ↦ x / ρ n) (abs_of_pos (hd (τ n)))
  have hCentreActual : Tendsto
      (fun n ↦ dist (c (τ n)-(a (τ n):ℂ)) (LInv p)/ρ n) atTop (𝓝 0) := by
    have hSum := hClearance.add hCentre
    rw [zero_add] at hSum
    apply squeeze_zero (fun n ↦ div_nonneg dist_nonneg (hρ n).le)
      (fun n ↦ ?_) hSum
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (dist_triangle (c₀ (τ n)) (compactRootLocalAnchor (some top) (c₀ (τ n))) (LInv p))
      (hρ n).le
  refine ⟨τ,d ∘ τ,ρ,hole,hτ,hστ,fun n ↦ hd (τ n),hρ,
    hd₀.comp hτ.tendsto_atTop,hρ₀,hτ.tendsto_atTop.eventually hLiteral,
    hRatio.comp hτ.tendsto_atTop,hD',hB,hReal,hCentreActual,hHole,hHole₀,hHoleRatio,hK,
    hRay,?_⟩
  intro ν hν z hz hStrip hAway
  apply hOuter ν hν z hz
  · change ∀ᶠ n in atTop,z n ∈ complexStrip at hStrip
    exact hStrip
  · exact hAway

variable {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {time : ℕ → ℝ} {D' : ContinuationData form} {p : R2} {lo hi K : Set M}

/-- The true inner ball at one quarter of clearance is interior; the
outer ray is in the actual native signed boundary chart, while every
child sample and the terminal point is the literal original sphere.
This builds the two endpoints, not the intermediate no-neck result. -/
theorem native_cylindrical_original_mixed_root_endpoints_with_annulus
    {δ : ℝ} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ time δ K Z v)
    {lo' hi' : ℝ → Set M} (hFill : NativePunctureRemovalOutcome D' lo' hi' K Z v w)
    (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {m : ℂ → M} {F : Finset ℂ}
    (hAnchor : NativeAffineRootAnchor time c r p)
    (hShape : NativePhysicalChartShape c r (univ : Set ℂ)) (hPlane : hShape.edge = none)
    (T : FrozenPayloadOnChart D' p lo hi K m (univ : Set ℂ))
    (hMap : NativePhysicalAffineMapReadback u σ c r m univ F)
    (hr : ∀ᶠ n in atTop,r n ≠ 0) :
    ∃ (τ : ℕ → ℕ) (d ρ hole : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n,0 < d n) ∧ (∀ n,0 < ρ n) ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
      let s := time ∘ τ
      let c' n := c (τ n)-(s n:ℂ)
      let b n := compactSignedNeckCenter top p (c' n)
      let ε n := |r (τ n)|
      (∀ n,0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ RadialBelow ε (fun n ↦ d n/4) ∧
      RadialBelow d ρ ∧ (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c' n)) ∧
      (∀ᶠ n in atTop, ball (c' n) (d n/4) ⊆ OpenC) ∧
      Tendsto b atTop (𝓝 0) ∧ (∀ n,(b n).im = 0) ∧
      Tendsto (fun n ↦ dist (c' n) (LInv p)/ρ n) atTop (𝓝 0) ∧
      (∀ n,0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n/ρ n) atTop (𝓝 0) ∧
      w p ∈ K ∧ w p ∈ (if top then hi' p.1 else lo' p.1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) s n
        (boundarySourceAffine top p (b n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (w p))) ∧
      (∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv p)) →
        (∀ᶠ n in atTop,L (z n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,hole (ν n) ≤ dist (z n) (LInv p)) →
        Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
          (L (z n)+(time (τ (ν n)),0))) atTop (𝓝 (w p))) ∧
      ∃ (child : ℝ → M) (R₀ : ℝ), MapsTo child univ K ∧ T.payload.attachmentValue ∈ K ∧
        Tendsto child atTop (𝓝 T.payload.attachmentValue) ∧
        ∀ t ≥ R₀, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) s n
          (L (c' n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
  obtain ⟨ν,hν,hνNZ⟩ := extraction_forall_of_eventually (fun _ : ℕ ↦ hr)
  obtain ⟨κ,k,hκ,_,hk,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Unit)
    (hW.strict.comp hν) (fun _ ↦ r ∘ ν) (fun _ ↦ hν.tendsto_atTop.eventually hr)
  let μ := ν ∘ κ
  have hμ : StrictMono μ := hν.comp hκ
  obtain ⟨ξ,d,ρ,hole,hξ,_,hd,hρ,hd₀,hρ₀,hD,hInner,hOuter,hB,hBR,
    hCentre,hHole,hHole₀,hHoleRatio,hK,hOut,hAnnulus⟩ :=
    (hW.refine hμ).exists_actual_boundary_root_sphere_annulus_cut hFill hp top hEdge
      (hAnchor.refine hμ) (hShape.refine hμ) hPlane (hμ.tendsto_atTop.eventually hr)
  let τ := μ ∘ ξ
  have hτ : StrictMono τ := hμ.comp hξ
  let c' n := c (τ n) - (time (τ n):ℂ)
  have hnz (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hνNZ (κ (ξ n)))
  have he₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,abs_zero] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  have hI : RadialBelow (fun n ↦ |r (τ n)|) (fun n ↦ d n/4) := by
    have hh := hInner.mul_const (4 : ℝ)
    rw [zero_mul] at hh
    refine hh.congr fun n ↦ ?_
    change (|r (τ n)|/d n)*4 = |r (τ n)|/(d n/4)
    rw [div_div_eq_mul_div]
    ring
  have hD' : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c' n) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [c',τ,cylindricalSphereClearance] using hn
  have hClear : ∀ᶠ n in atTop,ball (c' n) (d n/4) ⊆ OpenC :=
    compact_boundary_root_mixed_inner_ball_open top hd hd₀ hD'
  have hTrace : w p ∈ (if top then hi' p.1 else lo' p.1) := by
    cases top
    · have h' : (p.1,(0 : ℝ)) = p := Prod.ext rfl hEdge.symm
      exact h' ▸ hFill.lower_trace p.1
    · have h' : (p.1,(1 : ℝ)) = p := Prod.ext rfl hEdge.symm
      exact h' ▸ hFill.upper_trace p.1
  obtain ⟨hKid,hMark,hLim,R₀,hIn⟩ := packed_original_root_sphere_child_ray T
    (hMap.refine hτ) (time ∘ τ) (hk ()) (hξ.tendsto_atTop.eventually (hSign ()))
  exact ⟨τ,d,ρ,hole,hτ,hW.strict.comp hτ,hd,hρ,hd₀,hρ₀,hnz,he₀,hI,hOuter,hD',hClear,hB,hBR,
    hCentre,hHole,hHole₀,hHoleRatio,hK,hTrace,hOut,hAnnulus,_,R₀,hKid,hMark,hLim,hIn⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_annulus_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_annulus_cut

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_original_mixed_root_endpoints_with_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_original_mixed_root_endpoints_with_annulus
