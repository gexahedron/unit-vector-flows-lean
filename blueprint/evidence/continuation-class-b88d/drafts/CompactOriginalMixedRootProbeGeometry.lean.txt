module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe

/-! True finite source sets for original mixed-root probe readback.
The existing geometric consumer is used with a local inserted-origin
presentation only inside the proof. The public finite sets and supplied
locally uniform readout remain exactly the actual compact constructor's
sets, and signed zero is allowed whenever its physical source is clean. -/

@[expose] public noncomputable section
open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- Use the actual physical and signed finite source sets. The raw
probe limit is nonzero; no nonzero condition is imposed on its transformed
signed coordinate. -/
theorem original_mixed_root_projected_true_sources_probe_limit
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none)
    (sel : ℕ → ℕ) (hSel : StrictMono sel) (shift : ℕ → ℝ)
    {q : R2} (top : Bool) (hq : q.2 = if top then 1 else 0)
    (width : ℕ → ℝ) (hWidth : ∀ n,0 < width n)
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/width n) atTop (𝓝 0))
    (ell : ℂ)
    (hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)-
        P.center inner (sel n))/(width n:ℂ)) atTop (𝓝 ell))
    (points : Fin N → Option ℂ) (F₀ F : Finset ℂ)
    (hSources : ∀ j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      width (P.scale j ∘ sel) (P.attachment j) (points j))
    (hPhysical : ∀ z,z ∈ F₀ ↔ ∃ j,points j = some z)
    (hSigned : ∀ z,z ∈ F ↔ compactBoundaryPhysicalOffset top z+ell ∈ F₀)
    (xRoot : M)
    (hUniform : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ)))
            (width n) z))) (fun _ ↦ xRoot) atTop (HP \ (F : Set ℂ)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip)
    (hProbe : Tendsto (fun n ↦ (x n-P.center inner (sel (τ n)))/(width (τ n):ℂ))
      atTop (𝓝 v))
    (hClosest : ∀ j,forest.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (sel (τ n))) ≤
        dist (x n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (x n)))
      atTop (𝓝 xRoot) := by
  classical
  let zeroPoint := compactBoundaryPhysicalOffset top (-ell)
  let G₀ := insert (0:ℂ) F₀
  let G := (insert zeroPoint F).filter (fun z ↦ z ∈ HP)
  have hZero : compactBoundaryPhysicalOffset top zeroPoint+ell = 0 := by
    dsimp only [zeroPoint]
    rw [compact_boundary_physical_offset_involutive top,neg_add_cancel]
  have hPhysical' (z : ℂ) : z ∈ G₀ ↔ z = 0 ∨ ∃ j,points j = some z := by
    simp only [G₀,Finset.mem_insert,hPhysical]
  have hSigned' (z : ℂ) : z ∈ G ↔ z ∈ HP ∧
      compactBoundaryPhysicalOffset top z+ell ∈ G₀ := by
    change z ∈ (insert zeroPoint F).filter (fun z ↦ z ∈ HP) ↔ _
    constructor
    · intro hz
      obtain ⟨hz,hHP⟩ := Finset.mem_filter.1 hz
      refine ⟨hHP,?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [hZero]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hSigned z).1 hz)
    · rintro ⟨hHP,hRaw⟩
      refine Finset.mem_filter.2 ⟨?_,hHP⟩
      rcases Finset.mem_insert.1 hRaw with hZero' | hRaw
      · have hz : z = zeroPoint :=
          compact_boundary_physical_offset_injective top
            (add_right_cancel (hZero'.trans hZero.symm))
        exact Finset.mem_insert.2 (Or.inl hz)
      · exact Finset.mem_insert_of_mem ((hSigned z).2 hRaw)
  have hUniform' := hUniform.mono
    (show HP \ (G : Set ℂ) ⊆ HP \ (F : Set ℂ) from by
      intro z hz
      refine ⟨hz.1,?_⟩
      intro hf
      exact hz.2 (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hf,hz.1⟩))
  exact original_mixed_root_projected_nearest_probe_limit
    P inner forest hNearest hRoot sel hSel shift top hq width hWidth hInner ell hDrift
    points G₀ G hSources hPhysical' hSigned' xRoot hUniform'
    τ hτ hv hStrip hProbe hClosest

/-- Specialize the exact projection drift at the actual clearance. -/
theorem original_mixed_root_clearance_true_sources_probe_limit
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none)
    (sel : ℕ → ℕ) (hSel : StrictMono sel) (shift : ℕ → ℝ)
    {q : R2} (top : Bool) (hq : q.2 = if top then 1 else 0)
    (width : ℕ → ℝ) (hWidth : ∀ n,0 < width n)
    (hClear : ∀ᶠ n in atTop,width n = cylindricalSphereClearance top (P.center inner (sel n)))
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/width n) atTop (𝓝 0))
    (points : Fin N → Option ℂ) (F₀ F : Finset ℂ)
    (hSources : ∀ j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      width (P.scale j ∘ sel) (P.attachment j) (points j))
    (hPhysical : ∀ z,z ∈ F₀ ↔ ∃ j,points j = some z)
    (hSigned : ∀ z,z ∈ F ↔
      compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ F₀)
    (xRoot : M)
    (hUniform : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ)))
            (width n) z))) (fun _ ↦ xRoot) atTop (HP \ (F : Set ℂ)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip)
    (hProbe : Tendsto (fun n ↦ (x n-P.center inner (sel (τ n)))/(width (τ n):ℂ))
      atTop (𝓝 v))
    (hClosest : ∀ j,forest.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (sel (τ n))) ≤
        dist (x n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (x n)))
      atTop (𝓝 xRoot) := by
  have hSelf : Tendsto (fun n ↦ width n/width n) atTop (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (hWidth n).ne').symm
  have hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)-
        P.center inner (sel n))/(width n:ℂ)) atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
    have hRaw := original_moving_root_projected_centre_drift top q hq
      (shift ∘ sel) (P.center inner ∘ sel) hWidth hClear hSelf
    simpa only [originalMovingRootProjectedCentre,Function.comp_apply,
      Complex.ofReal_one,mul_one] using hRaw
  exact original_mixed_root_projected_true_sources_probe_limit P inner forest hNearest hRoot
    sel hSel shift top hq width hWidth hInner (if top then Complex.I else -Complex.I) hDrift
    points F₀ F hSources hPhysical hSigned xRoot hUniform τ hτ hv hStrip hProbe hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_projected_true_sources_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_projected_true_sources_probe_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_clearance_true_sources_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_clearance_true_sources_probe_limit
