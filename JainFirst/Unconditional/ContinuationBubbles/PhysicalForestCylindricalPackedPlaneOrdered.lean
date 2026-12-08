module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneRays
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonOrdered

/-! Native interior windows and simultaneous occupied-lens marks on
one actual cylindrical clock. The moving graph datum supplies the
physical equation and density; no fixed-brane or compact-target
replacement is made. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

variable [FiniteDimensional ℝ E]

/-- The selected native moving graph and its local density persist
under a literal strict original selection of the same horizontal clock. -/
theorem SelectedBubbleGraphInput.refineOriginalForPackedPlane
    {hf : form.IsNondegenerate} {D' : ContinuationData form} {G : Gauge}
    {A : Set R2} {K : Set M} (h : SelectedBubbleGraphInput hf D' G u σ a A K)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    SelectedBubbleGraphInput hf D' G u (σ ∘ τ) (a ∘ τ) A K :=
  ⟨h.graph_compact,fun n ↦ h.graph_smooth (τ n),fun n ↦ h.graph_confined (τ n),
    hτ.tendsto_atTop.eventually h.native,hτ.tendsto_atTop.eventually h.graph_equation,
    h.tame_neighborhood⟩

/-- This witness contains only the original moving physical maps and
their native density. At discarded early indices the open local window
can be empty; the actual eventual outer ball is never replaced. -/
structure NativePackedPlaneOpenWindows (D' : ContinuationData form)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (q : R2) (K : Set M) (c : ℕ → ℂ) (ρ : ℕ → ℝ) where
  win : ℕ → Set R2
  isOpen : ∀ n, IsOpen (win n)
  localStrip : ∀ n, win n ⊆ openStrip ∩ ball q 1
  smooth : ∀ n, ContMDiffOn IR I ∞ (selectedBubbleWindowMap u σ a n) (win n)
  confined : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) (win n) K
  equation : ∀ n z,z ∈ win n → LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) z
  density : ∀ n z,L z ∈ win n → selectedShiftedBubbleDensity u σ a n z =
    localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z)
  outer : ∀ᶠ n in atTop, MapsTo L (ball (c n) (ρ n)) (win n)

/-- Native windows are constructed from the true eventual local
formulas in the original selected graph and the actual cleared ball. -/
theorem native_packed_plane_open_windows_of_selected_graph
    {hf : form.IsNondegenerate} {D' : ContinuationData form} {G : Gauge}
    {q : R2} {K : Set M} (hData : SelectedBubbleGraphInput hf D' G u σ a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    {c : ℕ → ℂ} {ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,ball (c n) (ρ n) ⊆ OpenC) :
    Nonempty (NativePackedPlaneOpenWindows D' u σ a q K c ρ) := by
  classical
  let A := closedBall q 1
  let U := openStrip ∩ ball q 1
  let w := selectedBubbleWindowMap u σ a
  let f := selectedShiftedBubbleDensity u σ a
  let Good (n : ℕ) := ∀ z ∈ OpenC ∩ L ⁻¹' A,
    LocalContinuationEquation D' (w n) (L z) ∧ f n z = localContinuationDensity D' (w n) (L z)
  let V (n : ℕ) : Set R2 := if Good n then U else ∅
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter isOpen_ball
  have hUV : U ⊆ closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hUA : U ⊆ A := inter_subset_right.trans ball_subset_closedBall
  have hV (n : ℕ) : IsOpen (V n) := by by_cases h : Good n <;> simp [V,h,hU]
  have hSub (n : ℕ) : V n ⊆ U := by by_cases h : Good n <;> simp [V,h]
  have hAt (n : ℕ) {z : R2} (hz : z ∈ V n) : Good n ∧ z ∈ U := by
    refine ⟨?_,hSub n hz⟩
    by_contra h
    simp [V,h] at hz
  have hLoc (n : ℕ) {z : ℂ} (hz : L z ∈ V n) :
      LocalContinuationEquation D' (w n) (L z) ∧ f n z = localContinuationDensity D' (w n) (L z) :=
    (hAt n hz).1 _ ⟨(hAt n hz).2.1,hUA (hAt n hz).2⟩
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation D' (w n) z := by
    have ht : L (LInv z) ∈ V n := by rwa [Complex.equivRealProdCLM.apply_symm_apply]
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hLoc n ht).1
  have hBall : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ L ⁻¹' ball q 1 := by
    have hO : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
      apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
      change L (LInv q) ∈ ball q 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact mem_ball_self one_pos
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 hO
    filter_upwards [hρ₀.eventually (Iio_mem_nhds (half_pos hr)),hc.eventually (ball_mem_nhds _ (half_pos hr))]
      with n hR₀ hC₀ z hz
    exact hR (mem_ball.2 ((dist_triangle z (c n) (LInv q)).trans_lt
      (by linarith [mem_ball.1 hz,mem_ball.1 hC₀])))
  have hGoodAt : ∀ᶠ n in atTop, Good n := hData.native
  have hPhys : ∀ᶠ n in atTop, MapsTo L (ball (c n) (ρ n)) (V n) := by
    filter_upwards [hGoodAt,hClear,hBall] with n hn ho hb z hz
    have hGood : Good n := hn
    change L z ∈ (if Good n then U else ∅)
    rw [ite_eq_left hGood]
    exact ⟨ho hz,hb hz⟩
  exact ⟨⟨V,hV,hSub,(fun n ↦ ((u (σ n)).compactStripShift_smooth (a n)).mono ((hSub n).trans hUV)),
    (fun n ↦ (hConf n).mono_left ((hSub n).trans hUV)),hEq,(fun n z hz ↦ (hLoc n hz).2),hPhys⟩⟩

variable [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Simultaneous ordered moving interior ghost samples from actual
arbitrary-finite-site clean tests. Convergence of the fixed tests is
used only away from the listed genuine old intrusions. The whole
annulus is never assumed to have vanishing energy. -/
theorem cylindrical_native_ordered_interior_ghost_readout_of_local_graph_and_clean_lens_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u σ a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {m : ℕ} (hm : 0 < m) (hσ : StrictMono σ)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0)) (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hClear : ∀ᶠ n in atTop,ball (c n) (w (Fin.last m) n) ⊆ OpenC)
    (F : InteriorNeckMiddleIndex m → Finset ℂ)
    (hMass : ∀ (i : InteriorNeckMiddleIndex m) T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in T,(w i.1 n)^2*selectedShiftedBubbleDensity u σ a n
        (planeRescale (c n) (w i.1 n) z)) atTop (𝓝 0))
    {x y : M}
    (hRays : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u σ a) c (w 0) (w (Fin.last m)) K x y) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (w i (τ n))) (openStrip ∩ ball q 1)) ∧
      Nonempty (NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ)) (c ∘ τ) (fun i ↦ w i ∘ τ) K x y F) := by
  obtain ⟨V⟩ := native_packed_plane_open_windows_of_selected_graph (D' := D') hData hConf hc (hw₀ (Fin.last m)) hClear
  have hOut : ∀ᶠ n in atTop, MapsTo L (ball (c n) (1*w (Fin.last m) n)) (V.win n) := by
    simpa only [one_mul] using V.outer
  have hVoid (i : InteriorNeckMiddleIndex m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : T ⊆ (↑(F i) : Set ℂ)ᶜ) : Tendsto (fun n ↦
        ∫ z in StripCompactness.affineFootprint (c n) (w i.1 n) T,selectedShiftedBubbleDensity u σ a n z)
        atTop (𝓝 0) :=
    native_interior_lens_zero_mass_original_footprint hT (fun n ↦ (hw i.1 n).ne') (hMass i T hT hTF)
  obtain ⟨rParent,hrParent,hP⟩ := hRays.outer
  obtain ⟨rChild,hC⟩ := hRays.inner
  obtain ⟨τ,hτ,hOrigin,hSite,hRead⟩ := exists_native_interior_ordered_mark_readout hm hσ hω D' he heS
    (isCompact_closedBall q 1) hK (mem_closedBall_self zero_le_one) hRays.marks.1 hRays.marks.2
    V.isOpen (fun n ↦ (V.localStrip n).trans (inter_subset_right.trans ball_subset_closedBall))
    V.smooth V.confined V.equation hc w hw hw₀ hRadial one_pos hOut
    (fun n ↦ (selected_shifted_bubble_density_control u σ a n).1) V.density F hVoid
    hRays.parent_mem hRays.child_mem hRays.parent_limit hRays.child_limit hrParent hP hC
  refine ⟨τ,hτ,hOrigin,?_,hRead⟩
  intro i
  filter_upwards [hSite i] with n hn
  simpa only [one_mul] using hn.mono_right (V.localStrip (τ n))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.SelectedBubbleGraphInput.refineOriginalForPackedPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.SelectedBubbleGraphInput.refineOriginalForPackedPlane

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_open_windows_of_selected_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_open_windows_of_selected_graph

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_native_ordered_interior_ghost_readout_of_local_graph_and_clean_lens_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_native_ordered_interior_ghost_readout_of_local_graph_and_clean_lens_mass
