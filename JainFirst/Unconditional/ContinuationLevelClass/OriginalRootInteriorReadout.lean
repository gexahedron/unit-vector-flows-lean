module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInterior

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorEndpointChain
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMass

/-! Keep the actual original root readout and all its marks instead of
forgetting it into a band-chain existence statement. The original clean
mass, source-window and gap arguments are unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}
  {a : ℕ → ℝ} {q : R2} {K : Set M} {x y : M} {f : ℝ → M}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- Retain the actual selected root readout, native lens masses and
source windows, with every mark equal to its original filled outer value.
The old compact-test and clean-gap premises remain unchanged. -/
theorem OriginalMovingRootOrderedTelescope.interior_readout_of_clean_tests
    (C : OriginalMovingRootOrderedTelescope P inner a L (fun n ↦ P.center inner n-(a n:ℂ)) K x y f)
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u
      (P.subsequence ∘ C.preselect ∘ C.bands.select) (a ∘ C.preselect ∘ C.bands.select) (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u
      (P.subsequence ∘ C.preselect ∘ C.bands.select) (a ∘ C.preselect ∘ C.bands.select) n) closedStrip K)
    {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto ((fun n ↦ P.center inner n-(a n:ℂ)) ∘ C.preselect ∘ C.bands.select)
      atTop (𝓝 (LInv q)))
    (hClear : ∀ᶠ n in atTop, ball (P.center inner (C.preselect (C.bands.select n))-
      (a (C.preselect (C.bands.select n)):ℂ)) (C.bands.width (Fin.last C.bands.m) n) ⊆ OpenC) :
    let sel := C.preselect ∘ C.bands.select
    let B := C.bands
    (∀ i T, IsCompact T → T ⊆ (↑(B.F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner (sel n)) (B.width i.1 n) T,
        continuationDensity D (u (P.subsequence (sel n))).map z) atTop (𝓝 0)) →
    (∀ (i : Fin B.m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (B.width i.castSucc ∘ τ) d → RadialBelow d (B.width i.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner (sel (τ (κ n)))) (d (κ n))
          nativeInteriorProbeRing, continuationDensity D (u (P.subsequence (sel (τ (κ n))))).map z)
          atTop (𝓝 0)) →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ sel ∘ τ) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L
        (ball (P.center inner (sel (τ n))-(a (sel (τ n)):ℂ)) (B.width i (τ n)))
        (openStrip ∩ ball q 1)) ∧
      (∀ i T, IsCompact T → T ⊆ (↑(B.F i) : Set ℂ)ᶜ →
        Tendsto (fun n ↦ ∫ z in T,(B.width i.1 (τ n))^2*
          selectedShiftedBubbleDensity u (P.subsequence ∘ sel ∘ τ) (a ∘ sel ∘ τ) n
            (planeRescale (P.center inner (sel (τ n))-(a (sel (τ n)):ℂ))
              (B.width i.1 (τ n)) z)) atTop (𝓝 0)) ∧
      ∃ (R : NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ sel ∘ τ) (a ∘ sel ∘ τ))
        (fun n ↦ P.center inner (sel (τ n))-(a (sel (τ n)):ℂ))
        (fun i ↦ B.width i ∘ τ) K x y B.F),
        ∀ i, R.mark i = x := by
  dsimp only
  intro hMass hGap
  let sel := C.preselect ∘ C.bands.select
  let B := C.bands
  let σ := P.subsequence ∘ sel
  let s := a ∘ sel
  let c (n : ℕ) := P.center inner (sel n)-(s n:ℂ)
  have hσ : StrictMono σ := P.strict.comp (C.prestrict.comp B.strict)
  have hsC (n : ℕ) : (s n:ℂ)+c n = P.center inner (sel n) := by simp [c]
  have hMass' (i : InteriorNeckMiddleIndex B.m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : T ⊆ (↑(B.F i) : Set ℂ)ᶜ) :
      Tendsto (fun n ↦ ∫ z in T,(B.width i.1 n)^2*selectedShiftedBubbleDensity u σ s n
        (planeRescale (c n) (B.width i.1 n) z)) atTop (𝓝 0) := by
    have hRad := B.separated i.1 (Fin.last B.m) (lt_of_le_of_ne (Fin.le_last _) i.2.2)
    have hIn := interior_neck_lens_compact_eventually_in_outer_ball (c := c) (B.width_pos i.1)
      (B.width_pos (Fin.last B.m)) hRad one_pos hT
    refine (hMass i T hT hTF).congr' ?_
    filter_upwards [hIn,hClear] with n hn hCl
    have hStrip : physicalBubbleFootprint ((s n:ℂ)+c n) (B.width i.1 n) T ⊆ closedStrip := by
      rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩
      have ht' := hn ht
      rw [one_mul] at ht'
      have hY := hCl ht'
      change (planeRescale (c n) (B.width i.1 n) t).im ∈ Ioo (0:ℝ) 1 at hY
      change ((s n:ℂ)+c n + B.width i.1 n • t).im ∈ Icc (0:ℝ) 1
      simpa only [Complex.add_im,Complex.ofReal_im,zero_add,planeRescale] using Ioo_subset_Icc_self hY
    change (∫ z in physicalBubbleFootprint (P.center inner (sel n)) (B.width i.1 n) T,
        continuationDensity D (u (σ n)).map z) = _
    simpa only [hsC] using integral_selected_native_affineFootprint u σ s n hT.measurableSet
      (c n) (B.width_pos i.1 n).ne' hStrip
  obtain ⟨b,hb⟩ := C.rays.inner
  have hRays : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u σ s) c
      (B.width 0) (B.width (Fin.last B.m)) K x y := by
    refine ⟨fun _ ↦ x,f,⟨C.rays.outer_mem,C.rays.mark_mem⟩,fun _ ↦ C.rays.outer_mem,
      (fun t ↦ C.rays.inner_mem (mem_univ t)),tendsto_const_nhds,C.rays.mark_limit,?_,⟨b,hb⟩⟩
    exact ⟨1,one_pos,fun t ht ↦ C.rays.outer t ⟨ht.1,ht.2.le⟩⟩
  obtain ⟨ψ,hψ,hσψ,hWin,⟨R⟩⟩ := cylindrical_native_ordered_interior_ghost_readout_of_local_graph_and_clean_lens_mass
    hω D' hK hData hConf he.2 he.1.contMDiff B.positive hσ hc B.width B.width_pos B.width_zero
      B.separated hClear B.F hMass' hRays
  have hEdges (i : Fin B.m) : R.mark i.succ = R.mark i.castSucc := by
    have hI0 : i.succ ≠ (0 : Fin (B.m+1)) := by exact Fin.succ_ne_zero _
    have hIL : i.castSucc ≠ Fin.last B.m := by exact Fin.castSucc_ne_last _
    obtain ⟨parent,hPar,hParL,rP,hrP,hOut⟩ := R.outer i.succ hI0
    obtain ⟨child,hCh,hChL,rC,hIn⟩ := R.inner i.castSucc hIL
    let c' := c ∘ ψ
    let lo := B.width i.castSucc ∘ ψ
    let hi := B.width i.succ ∘ ψ
    have hClear' : ∀ᶠ n in atTop, ball (c' n) (hi n) ⊆ OpenC := by
      filter_upwards [hWin i.succ] with n hn z hz
      exact (hn hz).1
    have hRays' : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u (σ ∘ ψ) (s ∘ ψ))
        c' lo hi K (R.mark i.succ) (R.mark i.castSucc) :=
      ⟨parent,child,⟨R.confined _,R.confined _⟩,hPar,hCh,hParL,hChL,⟨rP,hrP,hOut⟩,⟨rC,hIn⟩⟩
    apply physical_packed_plane_interior_marks_eq_of_original_clean_ring_mass hω D' hK
      (hData.refineOriginalForPackedPlane hψ) (fun n ↦ hConf (ψ n)) he.2 he.1 (hc.comp hψ.tendsto_atTop)
      (fun n ↦ B.width_pos _ _) (fun n ↦ B.width_pos _ _)
      ((B.width_zero _).comp hψ.tendsto_atTop) ((B.width_zero _).comp hψ.tendsto_atTop)
      ((B.separated _ _ (by change i.val < i.val+1; omega)).comp hψ.tendsto_atTop) hClear' hRays'
    intro τ d hτ hd hD₀ hLo hHi
    obtain ⟨κ,hκ,hZero⟩ := hGap i (ψ ∘ τ) d (hψ.comp hτ) hd hD₀ hLo hHi
    refine ⟨κ,hκ,hZero.congr' ?_⟩
    have hIn' := interior_neck_lens_compact_eventually_in_outer_ball (c := c' ∘ τ)
      hd (fun n ↦ B.width_pos i.succ (ψ (τ n))) hHi one_pos nativeInteriorProbeRing_compact
    filter_upwards [hκ.tendsto_atTop.eventually hIn',(hτ.comp hκ).tendsto_atTop.eventually hClear']
      with n hMaps hCl
    have hStrip : MapsTo L (planeRescale (c' (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing) closedStrip := by
      rintro z ⟨t,ht,rfl⟩
      exact Ioo_subset_Icc_self (hCl (by simpa only [one_mul,Function.comp_apply,hi] using hMaps ht))
    have hEq := integral_original_neck_probe u σ s (ψ (τ (κ n))) (A := L)
      Complex.volume_preserving_equiv_real_prod Complex.measurableEquivRealProd.measurableEmbedding hStrip
    rw [original_neck_probe_rescaled_ring_eq_physical_footprint,
      show c' (τ (κ n))+(s (ψ (τ (κ n))):ℂ) = P.center inner (sel (ψ (τ (κ n)))) by simp [c',c]] at hEq
    change (∫ z in physicalBubbleFootprint (P.center inner (sel (ψ (τ (κ n))))) (d (κ n))
        nativeInteriorProbeRing, continuationDensity D (u (σ (ψ (τ (κ n))))).map z) =
      (∫ z in planeRescale (c' (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
        selectedShiftedBubbleDensity u σ s (ψ (τ (κ n))) z)
    simpa only [Complex.equivRealProdCLM.symm_apply_apply] using hEq.symm
  have hAll (i : Fin (B.m+1)) : R.mark i = x := by
    have hConst : ∀ j : Fin (B.m+1), R.mark j = R.mark 0 := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ k hk => exact (hEdges k).trans hk
    exact (hConst i).trans ((hConst (Fin.last B.m)).symm.trans R.last)
  refine ⟨ψ,hψ,hσψ,hWin,?_,R,hAll⟩
  intro i T hT hTF
  exact (hMass' i T hT hTF).comp hψ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_clean_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_clean_tests
