module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRay
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingGeometry
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! The selected original level and its removable filling supply the
definite outer neck mark. The upper-edge sample is in the actual signed
boundary chart; neither the filling nor the ordered level is resampled. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Literal equality of the signed old-level sample and the ray in the
original boundary chart. In particular the upper sample runs to the
left in physical coordinates, as required by the holomorphic upper chart. -/
theorem native_root_level_signed_ray_eq_boundarySourceAffine
    (top : Bool) (p : R2) (hp : p.2 = if top then 1 else 0) (c : ℂ) (t : ℝ) :
    L (compactRootLocalAnchor (some top) c + ((if top then -t else t : ℝ) : ℂ)) =
      boundarySourceAffine top p (compactSignedNeckCenter top p c + (t : ℂ)) := by
  calc
    _ = L (boundaryAffine top c.re t (1 : ℂ)) := by
      rw [boundaryAffine_eq_descendant_signed_plane]
      cases top <;> simp [compactRootLocalAnchor,planeRescale,Complex.real_smul]
    _ = _ := by
      rw [← compactSignedNeck_boundaryAffine top hp]
      simp [planeRescale,Complex.real_smul]

/-- Same packet and genuine filled value; the centre is untouched at
interior sites, and for an edge it is projected to the literal original
edge. Its physical clearance from the raw Hofer point and all requested
widths vanish relative to the single outer cut. No relation between a
prior cut and the chosen cut is assumed. The proof also keeps the exact
signed divergence of the original level shift, when present. -/
theorem NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_ray
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (edge : Option Bool)
    (hEdge : ∀ top, edge = some top → p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv p))) (hcS : ∀ᶠ n in atTop, c n ∈ complexStrip)
    {ι : Type} [Fintype ι] (width : ι → ℕ → ℝ) (hWidth : ∀ i, Tendsto (width i) atTop (𝓝 0)) :
    let b := fun n ↦ compactRootLocalAnchor edge (c n)
    let top := edge.getD false
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ l : Filter ℝ, Tendsto a atTop l → Tendsto (a ∘ τ) atTop l) ∧
      Tendsto (fun n ↦ dist (b (τ n)) (LInv p) / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (b (τ n)) / ρ n) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧
      w p ∈ K ∧
      (∀ n (t : ℝ), L (b (τ n) + ((if top then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
          (a (τ n),0) ∈ closedStrip) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ stripMap (u (σ (τ n))).map
          (L (b (τ n) + ((if top then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
          (a (τ n),0))) atTop (𝓝 (w p)) := by
  dsimp only
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcS
  let ν (n : ℕ) := n + N
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  have hCν (n : ℕ) : c (ν n) ∈ complexStrip := hN _ (Nat.le_add_left _ _)
  let b := fun n ↦ compactRootLocalAnchor edge (c n)
  have hb : Tendsto b atTop (𝓝 (LInv p)) := compactRootLocalAnchor_tendsto edge hc hEdge
  have hbS (n : ℕ) : (b ∘ ν) n ∈ complexStrip := by
    cases edge with
    | none => exact hCν n
    | some top =>
      cases top <;> simp [b,Function.comp_apply,complexStrip,compactRootLocalAnchor,descendantBoundaryAnchor]
  let d : Option ι → ℕ → ℝ
    | none => fun n ↦ dist (c n) (b n)
    | some i => width i
  have hd : ∀ i, Tendsto (d i) atTop (𝓝 0) := by
    intro i
    cases i with
    | none => simpa only [d,dist_self] using hc.dist hb
    | some i => exact hWidth i
  have hWν := hW.refine hν
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hCentre,hWidths,hIn,hOut⟩ :=
    exists_native_filled_level_outer_neck_ray u (edge.getD false)
      hWν.values_off hFilled.smooth.continuousOn hFilled.eq_off hp
      hW.punctures_in_strip (hb.comp hν.tendsto_atTop) hbS (fun i ↦ d i ∘ ν)
      (fun i ↦ (hd i).comp hν.tendsto_atTop)
  have hντ : StrictMono (ν ∘ τ) := hν.comp hτ
  refine ⟨ν ∘ τ,ρ,hντ,hW.strict.comp hντ,hρ,hρ₀,(fun _ ha ↦ ha.comp hντ.tendsto_atTop),
    hCentre,?_,(fun i ↦ hWidths (some i)),hFilled.confined (hW.punctures_in_strip hp),hIn,hOut⟩
  simpa only [d,Function.comp_apply,abs_of_nonneg dist_nonneg] using hWidths none

/-- The selected band's outer ray in the exact upper/lower source
parameter used by the physical boundary attachment theorem. Its centre
is real and tends to zero on the same refinement; every prelimit
evaluation belongs to the unchanged original selected level sequence. -/
theorem NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_ray
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv p))) (hcS : ∀ᶠ n in atTop, c n ∈ complexStrip)
    {ι : Type} [Fintype ι] (width : ι → ℕ → ℝ) (hWidth : ∀ i, Tendsto (width i) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ l : Filter ℝ, Tendsto a atTop l → Tendsto (a ∘ τ) atTop l) ∧
      Tendsto (compactSignedNeckCenter top p ∘ c ∘ τ) atTop (𝓝 0) ∧
      (∀ n, (compactSignedNeckCenter top p (c (τ n))).im = 0) ∧
      Tendsto (fun n ↦ dist (compactRootLocalAnchor (some top) (c (τ n))) (LInv p) / ρ n)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (compactRootLocalAnchor (some top) (c (τ n))) / ρ n)
        atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧ w p ∈ K ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ) n
          (boundarySourceAffine top p (compactSignedNeckCenter top p (c (τ n)) +
            (ρ n*t : ℝ)))) atTop (𝓝 (w p)) := by
  obtain ⟨τ,ρ,hτ,hστ,hρ,hρ₀,hShift,hCentre,hClearance,hWidth',hK,_hIn,hOut⟩ :=
    hW.exists_filled_root_level_outer_neck_ray hFilled hp (some top)
      (fun t ht ↦ by cases (Option.some.inj ht); exact hEdge) hc hcS width hWidth
  have hC := (compactSignedNeckCenter_tendsto top hc).comp hτ.tendsto_atTop
  refine ⟨τ,ρ,hτ,hστ,hρ,hρ₀,hShift,hC,(fun n ↦ compactSignedNeckCenter_real _ _ _),
    hCentre,hClearance,hWidth',hK,?_⟩
  intro t ht
  simpa only [Option.getD_some,native_root_level_signed_ray_eq_boundarySourceAffine top p hEdge,
    selectedBubbleWindowMap_eq,Function.comp_apply] using hOut t ht

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_root_level_signed_ray_eq_boundarySourceAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_root_level_signed_ray_eq_boundarySourceAffine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_ray


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_ray
