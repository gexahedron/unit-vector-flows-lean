module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscFences
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactAncestorFences
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCommonChain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorLiteralWidths
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
import all JainFirst.StripCompactnessRescaling

/-! Literal finite ordered signed geometry between an actual packed
disc and its genuine nearest same-edge disc ancestor. One original
selection simultaneously retains the real old-core fences. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The retained ordered axes, old-lens fences, and refinable vacant
interval fences. The moving-brane graph analysis consumes these as
source geometry; they do not supply a global energy-residual claim. -/
structure CylindricalPackedDiscOrderedFences
    (P : PhysicalAffinePacking u δ N) (inner outer : Fin N) (top : Bool)
    (q : R2) (s : ℕ → ℝ) where
  select : ℕ → ℕ
  strict : StrictMono select
  original_strict : StrictMono (P.subsequence ∘ select)
  m : ℕ
  positive : 0 < m
  width : Fin (m+1) → ℕ → ℝ
  width_pos : ∀ i n, 0 < width i n
  width_zero : ∀ i, Tendsto (width i) atTop (𝓝 0)
  first : width 0 = actualPackedBoundaryWidth (P.scale inner) ∘ select
  last : width (Fin.last m) = actualPackedBoundaryWidth (P.scale outer) ∘ select
  first_abs : ∀ᶠ n in atTop, width 0 n = |P.scale inner (select n)|
  last_abs : ∀ᶠ n in atTop, width (Fin.last m) n = |P.scale outer (select n)|
  ordered : ∀ i j, i < j → RadialBelow (width i) (width j)
  edge : q.2 = if top then 1 else 0
  projected_center : ∀ᶠ n in atTop,
    originalMovingRootProjectedCentre top q s (P.center inner) (select n) = P.center inner (select n)
  F : SignedBoundaryNeckMiddleIndex m → Finset ℂ
  in_halfplane : ∀ i,(F i : Set ℂ) ⊆ HP
  inner_rate : ∀ i : SignedBoundaryNeckMiddleIndex m,
    Tendsto (fun n ↦ P.scale inner (select n)/width i.1 n) atTop (𝓝 0)
  ancestor_rate : ∀ (i : SignedBoundaryNeckMiddleIndex m) j,
    NativeAffineParent (fun j ↦ P.center j ∘ select) (fun j ↦ P.scale j ∘ select) P.attachment inner j →
    Tendsto (fun n ↦ width i.1 n/P.scale j (select n)) atTop (𝓝 0)
  old_tests : ∀ i T, IsCompact T →
    Disjoint T (((F i).map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) →
    ∀ k : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (select n)) (width i.1 n) T)
      (oldNativeTrimUnion P.center P.scale P.domain P.attachment (select n) k)
  signed_tests : ∀ i T, IsCompact T → T ⊆ HP \ (↑(F i) : Set ℂ) →
    ∀ k : ℕ, ∀ᶠ n in atTop, Disjoint
      (originalNeckProbeFootprint (boundarySourceAffine top q) (s (select n))
        (planeRescale (compactSignedNeckCenter top q (P.center inner (select n)-(s (select n):ℂ)))
          (width i.1 n) '' T))
      (oldNativeTrimUnion P.center P.scale P.domain P.attachment (select n) k)
  gaps : ∀ (i : Fin m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
    RadialBelow (width i.castSucc ∘ τ) d → RadialBelow d (width i.succ ∘ τ) →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ StrictMono (P.subsequence ∘ (select ∘ τ ∘ κ)) ∧
      Tendsto (fun n ↦ P.scale inner (select (τ (κ n)))/d (κ n)) atTop (𝓝 0) ∧
      (∀ j, NativeAffineParent (fun j ↦ P.center j ∘ (select ∘ τ ∘ κ))
        (fun j ↦ P.scale j ∘ (select ∘ τ ∘ κ)) P.attachment inner j →
        Tendsto (fun n ↦ d (κ n)/P.scale j (select (τ (κ n)))) atTop (𝓝 0)) ∧
      (∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ k : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (select (τ (κ n)))) (d (κ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (select (τ (κ n))) k)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, Disjoint
        (originalNeckProbeFootprint (boundarySourceAffine top q) (s (select (τ (κ n))))
          (planeRescale
            (compactSignedNeckCenter top q (P.center inner (select (τ (κ n)))-(s (select (τ (κ n))):ℂ)))
            (d (κ n)) '' nativeBoundaryProbeRing))
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (select (τ (κ n))) k))

theorem PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences
    (P : PhysicalAffinePacking u δ N) (inner outer : Fin N)
    (hNear : immediateNativeAncestor P inner outer)
    (shape : ∀ j, NativePhysicalChartShape (P.center j) (P.scale j) (P.domain j))
    (top : Bool) (hEdge₀ : (shape inner).edge = some top) (hEdge₁ : (shape outer).edge = some top)
    (q : R2) (s : ℕ → ℝ)
    (hA₀ : NativeAffineRootAnchor s (P.center inner) (P.scale inner) q)
    (hA₁ : NativeAffineRootAnchor s (P.center outer) (P.scale outer) q) :
    Nonempty (CylindricalPackedDiscOrderedFences P inner outer top q s) := by
  classical
  let ε := actualPackedBoundaryWidth (P.scale inner)
  let ρ := actualPackedBoundaryWidth (P.scale outer)
  obtain ⟨hp,_,_,hε,hε₀,hCentre,hSign₀⟩ := (shape inner).signed_neck_anchor hEdge₀ hA₀
  obtain ⟨_,_,_,hρ,hρ₀,_,hSign₁⟩ := (shape outer).signed_neck_anchor hEdge₁ hA₁
  have hRatio : RadialBelow ε ρ :=
    actualPackedBoundaryWidth_ratio_tendsto (P.scale_nonzero inner) (P.scale_nonzero outer)
      hNear.1.choose_spec.2.2
  obtain ⟨τ,m,w,_,hτ,_,hm,hw,hw₀,hwFirst,hwLast,_,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hε hρ hε₀ hρ₀ hRatio P.strict
  let Tτ := hτ.tendsto_atTop
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (SignedBoundaryNeckMiddleIndex m) := Fintype.ofFinite _
  have hOuter := P.cylindrical_packed_disc_outer_width_bound inner outer hNear
  have hMajor {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (j : Fin N)
      (hj : NativeAffineParent (fun j ↦ P.center j ∘ ψ) (fun j ↦ P.scale j ∘ ψ) P.attachment inner j) :
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ (ψ n) ≤ |P.scale j (ψ n)| := by
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hψ hj)
    exact ⟨γ,hγ,hψ.tendsto_atTop.eventually hn⟩
  have hwOuter (i : SignedBoundaryNeckMiddleIndex m) : RadialBelow (w i.1) (ρ ∘ τ) := by
    rw [← hwLast]
    exact hwRad _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2)
  have hFirst' : ∀ᶠ n in atTop,w 0 n = |P'.scale inner n| := by
    filter_upwards [Tτ.eventually hSign₀] with n hn
    rw [hwFirst]
    exact hn.1
  have hInner (i : SignedBoundaryNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) :=
    P'.original_moving_root_signed_width_rate inner (fun n ↦ hw _ n) hFirst'
      (hwRad _ _ (Fin.pos_iff_ne_zero.2 i.2.1))
  have hAnc (i : SignedBoundaryNeckMiddleIndex m) (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
      (hPt : Tendsto (fun n ↦ (P'.center inner n-P'.center j n)/(P'.scale j n:ℂ)) atTop (𝓝 q))
      (hSc : Tendsto (fun n ↦ P'.scale inner n/P'.scale j n) atTop (𝓝 0)) :
      Tendsto (fun n ↦ w i.1 n/P'.scale j n) atTop (𝓝 0) := by
    obtain ⟨γ,hγ,hn⟩ := hMajor hτ j ⟨q,hq,hPt,hSc⟩
    exact signed_middle_width_ratio_of_outer_bound (hw _) (fun n ↦ hρ (τ n)) (hwOuter i) hγ hn
  have hOld (j : Fin N) : ∀ᶠ n in atTop,(P'.center j n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [Tτ.eventually ((shape j).eventually_local_center_in_strip (fun _ ↦ 0)
      (P.scale_nonzero j))] with n hn
    simpa [complexStrip,P',PhysicalAffinePacking.refineOriginal] using hn
  obtain ⟨κ,F,hκ,_,hF,hTests⟩ := exists_signed_boundary_common_native_clean_lenses_of_ancestor_rates top
    P'.center P'.scale P'.domain P'.attachment inner (fun i : SignedBoundaryNeckMiddleIndex m ↦ w i.1)
    (Tτ.eventually ((shape inner).literalEdge top hEdge₀)) hOld
    (fun i ↦ hw i.1) P'.scale_nonzero P'.domain_closed hInner (P'.pair inner) hAnc P'.strict
  let sel := τ ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  let TSel := hSel.tendsto_atTop
  let P'' := P.refineOriginal sel hSel
  let W (i : Fin (m+1)) := w i ∘ κ
  have hFirst : W 0 = ε ∘ sel := by
    funext n
    exact congrFun hwFirst (κ n)
  have hLast : W (Fin.last m) = ρ ∘ sel := by
    funext n
    exact congrFun hwLast (κ n)
  have hFirstAbs : ∀ᶠ n in atTop,W 0 n = |P.scale inner (sel n)| :=
    hκ.tendsto_atTop.eventually hFirst'
  have hLastAbs : ∀ᶠ n in atTop,W (Fin.last m) n = |P.scale outer (sel n)| := by
    rw [hLast]
    exact (TSel.eventually hSign₁).mono fun _ h ↦ h.1
  have hOuter' (j : Fin N) (hj : NativeAffineParent P''.center P''.scale P''.attachment inner j) :
      ∃ γ > 0, ∀ᶠ n in atTop,γ*W (Fin.last m) n ≤ |P''.scale j n| := by
    rw [hLast]
    exact hMajor hSel j hj
  have hGap' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W i.castSucc) d) (hJ : RadialBelow d (W i.succ)) :
      ∀ j,RadialBelow (nativeRadialDistance P''.center inner j (W 0)) d ∨
        RadialBelow d (nativeRadialDistance P''.center inner j (W 0)) := by
    have hh := native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P'.center inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hwRad _ _ Fin.castSucc_lt_succ)
      (hGap i) hκ hd hI hJ
    intro j
    have he : nativeRadialDistance P''.center inner j (W 0) =
        nativeRadialDistance P'.center inner j (ε ∘ τ) ∘ κ := by
      funext n
      simp only [nativeRadialDistance,Function.comp_def,hFirst,sel,P',P'',PhysicalAffinePacking.refineOriginal]
    rw [he]
    exact hh j
  have hProjected : ∀ᶠ n in atTop,
      originalMovingRootProjectedCentre top q s (P.center inner) (sel n) = P.center inner (sel n) := by
    filter_upwards [TSel.eventually hCentre] with n hn
    exact hn
  have hOffContinuous : Continuous (compactBoundaryPhysicalOffset top) := by
    cases top
    · exact continuous_id
    · exact continuous_neg
  refine ⟨⟨sel,hSel,P.strict.comp hSel,m,hm,W,(fun i n ↦ hw i (κ n)),
    (fun i ↦ (hw₀ i).comp hκ.tendsto_atTop),hFirst,hLast,hFirstAbs,hLastAbs,
    (fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop),hp,hProjected,F,hF,
    (fun i ↦ (hInner i).comp hκ.tendsto_atTop),?_,(fun i T hT hTF k ↦ hTests i T hT hTF k),?_,?_⟩⟩
  · intro i j hj
    obtain ⟨γ,hγ,hn⟩ := hMajor hSel j hj
    exact signed_middle_width_ratio_of_outer_bound (fun n ↦ hw _ (κ n)) (fun n ↦ hρ (sel n))
      ((hwOuter i).comp hκ.tendsto_atTop) hγ hn
  · intro i T hT hTF k
    have hDis : Disjoint (compactBoundaryPhysicalOffset top '' T)
        (((F i).map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) := by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨z,hz,rfl⟩ he
      obtain ⟨v,hv,hEq⟩ := Finset.mem_map.1 he
      exact (hTF hz).2 ((compact_boundary_physical_offset_injective top hEq) ▸ hv)
    filter_upwards [hTests i _ (hT.image hOffContinuous) hDis k,hProjected] with n hDis' he
    rw [original_moving_root_signed_lens_footprint_eq,he,cylindrical_packed_disc_signed_physical_footprint]
    exact hDis'
  · intro i ψ d hψ hd hSmall hLarge
    obtain ⟨χ,hχ,hχO,hIn,hAr,hFence⟩ := P''.cylindrical_packed_disc_vacant_gap_fences
      inner W (fun i n ↦ hw i (κ n)) (fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop)
      hFirstAbs hOuter' hGap' i ψ d hψ hd hSmall hLarge
    refine ⟨χ,hχ,hχO,hIn,hAr,hFence,?_⟩
    intro k
    have hRing : (0 : ℂ) ∉ compactBoundaryPhysicalOffset top '' nativeBoundaryProbeRing := by
      rintro ⟨z,hz,he⟩
      have h0 : compactBoundaryPhysicalOffset top 0 = 0 := by cases top <;> simp [compactBoundaryPhysicalOffset]
      have hEq : z = 0 := compact_boundary_physical_offset_injective top (he.trans h0.symm)
      exact (nativeBoundaryProbeRing_off_zero hz).2 (by simpa only [mem_singleton_iff] using hEq)
    filter_upwards [hFence _ (nativeBoundaryProbeRing_compact.image hOffContinuous) hRing k,
      (hψ.comp hχ).tendsto_atTop.eventually hProjected] with n hDN he
    simp only [Function.comp_apply] at he
    rw [original_moving_root_signed_lens_footprint_eq,he,cylindrical_packed_disc_signed_physical_footprint]
    exact hDN

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences
