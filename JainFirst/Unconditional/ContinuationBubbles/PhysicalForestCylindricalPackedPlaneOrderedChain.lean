module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanMassInput
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorEndpointChain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorLiteralWidths
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestInteriorCommonFences

/-! From the selected native fixed-clean-test result to the complete
interior ordered physical chain. Real cylindrical endpoint rays, old
physical intrusion sets, and original samples all use the same clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option maxRecDepth 8192

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

/-- The two original endpoint rays keep their actual limit functions,
and only their native samples are composed with the strict selection. -/
def NativePackedPlaneInteriorRays.refineOriginal {M : Type} [MetricSpace M]
    {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} {K : Set M} {x y : M}
    (H : NativePackedPlaneInteriorRays v c ε ρ K x y) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativePackedPlaneInteriorRays (v ∘ τ) (c ∘ τ) (ε ∘ τ) (ρ ∘ τ) K x y := by
  refine ⟨H.parent,H.child,H.marks,H.parent_mem,H.child_mem,H.parent_limit,H.child_limit,?_,?_⟩
  · obtain ⟨b,hb,hOut⟩ := H.outer
    exact ⟨b,hb,fun t ht ↦ (hOut t ht).comp hτ.tendsto_atTop⟩
  · obtain ⟨a,hIn⟩ := H.inner
    exact ⟨a,fun t ht ↦ (hIn t ht).comp hτ.tendsto_atTop⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- Read all adjacent comparisons of one actual cylindrical interior
mark packet. The outer clearance is the already selected local strip
window and the real parent cap is common to the whole ordered chain. -/
theorem physical_packed_plane_adjacent_marks_of_native_clean_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence s (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence s n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n,0 < w i n)
    (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    {floor : ℕ → ℝ} (hFloorPos : ∀ n,0 ≤ floor n)
    {C : ℝ} (hFloorCap : ∀ᶠ n in atTop,floor n ≤ C*w 0 n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U * |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : ∀ i, ∀ᶠ n in atTop, MapsTo L
      (ball (P.center inner n-(s n:ℂ)) (w i n)) (openStrip ∩ ball q 1))
    {x y : M} {F : InteriorNeckMiddleIndex m → Finset ℂ}
    (hMark : NativeInteriorOrderedMarkReadout (selectedBubbleWindowMap u P.subsequence s)
      (fun n ↦ P.center inner n-(s n:ℂ)) w K x y F) :
    ∀ k : Fin m,hMark.mark k.succ = hMark.mark k.castSucc := by
  have hLe {i j : Fin (m+1)} (hij : i ≤ j) : ∀ᶠ n in atTop,w i n ≤ w j n := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · have hT : Tendsto (fun n ↦ w i n/w j n) atTop (𝓝 0) := hRadial _ _ h
      filter_upwards [hT.eventually (Iio_mem_nhds one_pos)] with n hn
      have hN : w i n < w j n := by simpa only [one_mul] using (div_lt_iff₀ (hw j n)).1 hn
      exact hN.le
  intro k
  have hOrd : k.castSucc < k.succ := by change k.val < k.val+1; omega
  have hK0 : k.succ ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1 = 0 at hh
    omega
  have hKL : k.castSucc ≠ Fin.last m := ne_of_lt (hOrd.trans_le (Fin.le_last _))
  obtain ⟨parent,hPK,hPar,hOut⟩ := hMark.outer k.succ hK0
  obtain ⟨child,hCK,hChild,hIn⟩ := hMark.inner k.castSucc hKL
  have hNonnegative : (0 : Fin (m+1)) ≤ k.castSucc := Fin.le_iff_val_le_val.2 (by simp)
  have hLow : ∀ᶠ n in atTop,max |P.scale inner n| (floor n) ≤ max C 1*w k.castSucc n := by
    filter_upwards [hFloorCap,hLe hNonnegative] with n hn hW
    apply max_le
    · calc
        |P.scale inner n| = w 0 n := (congrFun hW0 n).symm
        _ ≤ w k.castSucc n := hW
        _ = 1*w k.castSucc n := (one_mul _).symm
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw k.castSucc n).le
    · calc
        floor n ≤ C*w 0 n := hn
        _ ≤ max C 1*w 0 n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw 0 n).le
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_left hW (zero_le_one.trans (le_max_right _ _))
  have hHier := hHierarchy.imp id (fun ⟨j,hj,U,hU⟩ ↦
    show ∃ j, immediateNativeAncestor P inner j ∧
      ∃ U : ℝ, ∀ᶠ n in atTop,w k.succ n ≤ U * |P.scale j n| from
    ⟨j,hj,U,by
      filter_upwards [hLe (Fin.le_last k.succ),hU] with n hn hm
      exact hn.trans hm⟩)
  have hClr : ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (w k.succ n) ⊆ OpenC :=
    (hClear k.succ).mono fun _ hn z hz ↦ (hn hz).1
  exact physical_packed_plane_empty_gap_marks_of_native_clean_mass hω D' P s inner hMass hK hData hConf
    he hei hc (hw k.castSucc) (hw k.succ) (hw₀ k.castSucc) (hw₀ k.succ) (hRadial _ _ hOrd)
    hFloorPos hLow hHier (hGap k) hClr
    ⟨parent,child,⟨hMark.confined _,hMark.confined _⟩,hPK,hCK,hPar,hChild,hOut,hIn⟩

/-- Construct the full original moving interior sample chain from the
native fixed-clean test result. Literal occupied widths, actual finite
old-site sets, native ghost rays and the adjacent empty-gap pressure
are all constructed here. The only analytic input is saturation on
fixed compact tests of the given actual packing and refinements. -/
theorem physical_packed_plane_ordered_chain_of_native_clean_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence s (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence s n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop,0 < ρ n)
    (hε₀ : Tendsto (fun n ↦ |P.scale inner n|) atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |P.scale inner n|) ρ)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U * |P.scale j n|)
    (hClear : ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC)
    {x y : M}
    (hRays : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u P.subsequence s)
      (fun n ↦ P.center inner n-(s n:ℂ)) (fun n ↦ |P.scale inner n|) ρ K x y) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel) y x) := by
  classical
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let ε (n : ℕ) := |P.scale inner n|
  have hε : ∀ᶠ n in atTop,0 < ε n := (P.scale_nonzero inner).mono fun _ hn ↦ abs_pos.2 hn
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hε.and hρ)
  let ν (n : ℕ) := n+k
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  have hνp (n : ℕ) := hk (ν n) (by dsimp [ν]; omega)
  obtain ⟨α,m,w,_old,hα,_,hm,hw,hw₀,hwFirst,hwLast,_hDist,hRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths (fun j ↦ P.center j ∘ ν) inner
      (fun n ↦ (hνp n).1) (fun n ↦ (hνp n).2)
      (hε₀.comp hν.tendsto_atTop) (hρ₀.comp hν.tendsto_atTop)
      (hRatio.comp hν.tendsto_atTop) (P.strict.comp hν)
  let τ := ν ∘ α
  have hτ : StrictMono τ := hν.comp hα
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hwFirst' : w 0 = fun n ↦ |P'.scale inner n| := hwFirst
  have hwLast' : w (Fin.last m) = ρ ∘ τ := hwLast
  have hHierarchy' :
      (¬ ∃ j, NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U * |P'.scale j n| := by
    rw [hwLast']
    exact native_ghost_hierarchy_refineOriginal P hτ inner hHierarchy
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n / w i.1 n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have h : RadialBelow (w 0) (w i.1) := hRad _ _ (Fin.pos_iff_ne_zero.2 i.2.1)
    change Tendsto (fun n ↦ w 0 n / w i.1 n) atTop (𝓝 0) at h
    rw [hwFirst'] at h
    refine h.congr fun n ↦ ?_
    show |P'.scale inner n| / w i.1 n = |P'.scale inner n / w i.1 n|
    rw [abs_div,abs_of_pos (hw i.1 n)]
  have hClosed (j : Fin N) : IsClosed (P'.domain j) := by
    rcases P'.domain_native j with h | h
    · exact h.symm ▸ isClosed_univ
    · exact h.symm ▸ (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨ξ,F,hξ,_,hF,hTests⟩ := exists_interior_common_finite_old_fences
    P'.center P'.scale P'.domain P'.attachment inner (fun i : InteriorNeckMiddleIndex m ↦ w i.1)
    (fun i ↦ hw i.1) P'.scale_nonzero hClosed hInner (P'.pair inner)
    (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner w hw hRad hHierarchy') P'.strict
  let sel := τ ∘ ξ
  have hSel : StrictMono sel := hτ.comp hξ
  let W (i : Fin (m+1)) := w i ∘ ξ
  let P'' := P.refineOriginal sel hSel
  have hWFirst : W 0 = ε ∘ sel := by funext n; exact congrFun hwFirst (ξ n)
  have hWLast : W (Fin.last m) = ρ ∘ sel := by funext n; exact congrFun hwLast' (ξ n)
  have hWpos (i : Fin (m+1)) (n : ℕ) : 0 < W i n := hw i (ξ n)
  have hWlim (i : Fin (m+1)) : Tendsto (W i) atTop (𝓝 0) := (hw₀ i).comp hξ.tendsto_atTop
  have hWOrd (i j : Fin (m+1)) (hij : i < j) : RadialBelow (W i) (W j) := (hRad i j hij).comp hξ.tendsto_atTop
  have hGap' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W i.castSucc) d) (hJ : RadialBelow d (W i.succ)) :
      ∀ j, RadialBelow (nativeRadialDistance P''.center inner j (ε ∘ sel)) d ∨
        RadialBelow d (nativeRadialDistance P''.center inner j (ε ∘ sel)) :=
    native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P'.center inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hRad _ _ (by change i.val < i.val+1; omega))
      (hGap i) hξ hd hI hJ
  have hHierarchy'' :
      (¬ ∃ j, NativeAffineParent P''.center P''.scale P''.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P'' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,W (Fin.last m) n ≤ U * |P''.scale j n| := by
    rw [hWLast]
    exact native_ghost_hierarchy_refineOriginal P hSel inner hHierarchy
  have hBalls : ∀ᶠ n in atTop,ball (c (sel n)) (W (Fin.last m) n) ⊆ OpenC := by
    rw [hWLast]
    exact hSel.tendsto_atTop.eventually hClear
  have hLensMass (i : InteriorNeckMiddleIndex m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : T ⊆ (↑(F i) : Set ℂ)ᶜ) : Tendsto (fun n ↦ ∫ z in T,(W i.1 n)^2*
        selectedShiftedBubbleDensity u (P.subsequence ∘ sel) (s ∘ sel) n
          (planeRescale (c (sel n)) (W i.1 n) z)) atTop (𝓝 0) := by
    have hAnc := native_ordered_ghost_ancestor_control_of_nearest_outer (P := P'') inner W
      hWpos hWOrd hHierarchy'' i
    have hSource (U : Set ℂ) (hU : IsCompact U) : ∀ᶠ n in atTop,
        MapsTo (planeRescale (c (sel n)) (W i.1 n)) U OpenC := by
      have hR := hWOrd i.1 (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) i.2.2)
      filter_upwards [hBalls,interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ sel)
        (hWpos i.1) (hWpos (Fin.last m)) hR one_pos hU] with n hn hm
      exact hm.mono_right (by simpa only [one_mul,Function.comp_apply] using hn)
    exact hMass sel hSel (W i.1) (hWpos i.1) (hWlim i.1) ((hInner i).comp hξ.tendsto_atTop)
      hAnc (F i) (hF i) (hTests i) hSource T hT hTF
  have hRays' : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel))
      (c ∘ sel) (W 0) (W (Fin.last m)) K x y := by
    rw [hWFirst,hWLast]
    exact hRays.refineOriginal hSel
  obtain ⟨ψ,hψ,hOrig,hSites,⟨mark⟩⟩ := cylindrical_native_ordered_interior_ghost_readout_of_local_graph_and_clean_lens_mass
    hω D' hK (hData.refineOriginalForPackedPlane hSel) (fun n ↦ hConf (sel n)) he hei.contMDiff hm (P.strict.comp hSel)
    (hc.comp hSel.tendsto_atTop) W hWpos hWlim hWOrd hBalls F hLensMass hRays'
  let orig := sel ∘ ψ
  have hOrigSel : StrictMono orig := hSel.comp hψ
  let P''' := P.refineOriginal orig hOrigSel
  let W' (i : Fin (m+1)) := W i ∘ ψ
  have hWFirst' : W' 0 = fun n ↦ |P'''.scale inner n| := by
    funext n
    exact congrFun hWFirst (ψ n)
  have hWLast' : W' (Fin.last m) = ρ ∘ orig := by
    funext n
    exact congrFun hWLast (ψ n)
  have hHierarchy''' :
      (¬ ∃ j, NativeAffineParent P'''.center P'''.scale P'''.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P''' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,W' (Fin.last m) n ≤ U * |P'''.scale j n| := by
    rw [hWLast']
    exact native_ghost_hierarchy_refineOriginal P hOrigSel inner hHierarchy
  have hGap'' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W' i.castSucc) d) (hJ : RadialBelow d (W' i.succ)) :
      ∀ j, RadialBelow (nativeRadialDistance P'''.center inner j (ε ∘ orig)) d ∨
        RadialBelow d (nativeRadialDistance P'''.center inner j (ε ∘ orig)) :=
    native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P''.center inner j (ε ∘ sel))
      (hWpos i.castSucc) (hWpos i.succ) (hWOrd _ _ (by change i.val < i.val+1; omega))
      (hGap' i) hψ hd hI hJ
  have hFloor : ∀ᶠ n in atTop,ε (orig n) ≤ (1:ℝ)*W' 0 n :=
    Eventually.of_forall fun n ↦ by rw [hWFirst',one_mul]; exact le_rfl
  have hEq := physical_packed_plane_adjacent_marks_of_native_clean_mass hω D' P''' (s ∘ orig) inner
    (hMass.refine hOrigSel) hK (hData.refineOriginalForPackedPlane hOrigSel) (fun n ↦ hConf (orig n))
    he hei (hc.comp hOrigSel.tendsto_atTop) W' (fun i n ↦ hWpos i (ψ n))
    (fun i ↦ (hWlim i).comp hψ.tendsto_atTop) (fun i j hij ↦ (hWOrd i j hij).comp hψ.tendsto_atTop)
    hWFirst' (fun n ↦ abs_nonneg (P.scale inner (orig n))) hFloor hHierarchy''' hGap'' hSites mark
  have hCenter : ∀ᶠ n in atTop,(c (orig n)).im ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [hSites (Fin.last m)] with n hn
    exact (hn (mem_ball_self (hWpos (Fin.last m) (ψ n)))).1
  obtain ⟨χ,hχ,hStrict,hChain⟩ := mark.exists_original_physical_neck_band_chain hm hOrig
    ((s ∘ sel) ∘ ψ) hCenter hEq
  exact ⟨orig ∘ χ,hOrigSel.comp hχ,hStrict,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_adjacent_marks_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_adjacent_marks_of_native_clean_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_ordered_chain_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_ordered_chain_of_native_clean_mass
