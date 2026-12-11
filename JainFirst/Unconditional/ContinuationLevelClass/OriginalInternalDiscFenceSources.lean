module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscData
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
import all JainFirst.StripCompactnessRescaling

/-! The actual internal disc constructor retains the source of every
finite exceptional point on its own selected ordered-band clock.
The recorded points are physical complex offsets; signed exceptional
points use the actual signed coordinate involution. No assertion is made for
an arbitrary pre-existing ordered-fence record. -/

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
local notation "HP" => boundaryHalfPlane

/-- Retain all actual old-chart alternatives while choosing the
signed clean-lens fences. Apart from the deliberately inserted
origin, each signed exception is the transformed limit of an actual
old chart that is smaller than the selected lens. -/
theorem exists_signed_boundary_common_native_clean_lenses_with_sources
    {J A : Type*} [Fintype J] [Fintype A] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) (d : A → ℕ → ℝ)
    (hc : ∀ᶠ n in atTop, (c inner n).im = if top then 1 else 0)
    (hC : ∀ j, ∀ᶠ n in atTop, (c j n).im ∈ Icc (0 : ℝ) 1)
    (hd : ∀ i n, 0 < d i n) (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    (hS : ∀ j, IsClosed (S j))
    (hInner : ∀ i, Tendsto (fun n ↦ r inner n/d i n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ i j q, q ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d i n/r j n) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (points : A → J → Option ℂ) (F : A → Finset ℂ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i j, IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ)
        (d i ∘ τ) (r j ∘ τ) (Z j) (points i j)) ∧
      (∀ i z, z ∈ F i ↔ z = 0 ∨
        ∃ j, points i j = some (compactBoundaryPhysicalOffset top z)) ∧
      (∀ i, (F i : Set ℂ) ⊆ HP) ∧
      ∀ i T, IsCompact T →
        Disjoint T (((F i).map (compactBoundaryPhysicalOffsetEmbedding top)) : Set ℂ) →
        ∀ m : ℕ, ∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
            (oldNativeTrimUnion c r S Z (τ n) m) := by
  classical
  obtain ⟨τ,points,F,hτ,hστ,hRoles,hRead,hAvoid⟩ :=
    exists_interior_common_finite_old_fences_with_sources c r S Z inner d
      hd hr hS hInner hPair hAnc hσ
  have hZero : compactBoundaryPhysicalOffset top 0 = 0 := by
    cases top <;> simp [compactBoundaryPhysicalOffset]
  refine ⟨τ,points,(fun i ↦ (F i).map (compactBoundaryPhysicalOffsetEmbedding top)),
    hτ,hστ,hRoles,?_,?_,?_⟩
  · intro i z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.1 hz
      rcases (hRead i p).1 hp with hp0 | ⟨j,hj⟩
      · subst p
        exact Or.inl hZero
      · right
        refine ⟨j,?_⟩
        change points i j = some
          (compactBoundaryPhysicalOffset top (compactBoundaryPhysicalOffset top p))
        rwa [compact_boundary_physical_offset_involutive top]
    · rintro (rfl | ⟨j,hj⟩)
      · exact Finset.mem_map.2 ⟨0,(hRead i 0).2 (Or.inl rfl),hZero⟩
      · exact Finset.mem_map.2
          ⟨compactBoundaryPhysicalOffset top z,
            (hRead i _).2 (Or.inr ⟨j,hj⟩),
            compact_boundary_physical_offset_involutive top z⟩
  · intro i z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.1 hz
    rcases (hRead i p).1 hp with hp0 | ⟨j,hj⟩
    · subst p
      change 0 ≤ (compactBoundaryPhysicalOffset top 0).im
      rw [hZero]
      exact le_rfl
    · have hRole := hRoles i j
      rw [hj] at hRole
      cases hRole with
      | intrusive _ hPt _ =>
        exact compact_boundary_native_intrusive_point_in_halfPlane top
          (fun n ↦ hd i (τ n)) (hτ.tendsto_atTop.eventually hc)
          (hτ.tendsto_atTop.eventually (hC j)) hPt
  · intro i T hT hDis m
    have hDis' : Disjoint T (F i : Set ℂ) := by
      simpa only [compact_boundary_physical_offset_map_twice] using hDis
    exact hAvoid i T hT hDis' m

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- Construct the actual internal disc fences and retain the same
old-chart alternatives on the returned clock. The finite signed
exceptions contain exactly the origin and the transformed physical
intrusive limits. All original ordered widths, ancestor rates,
compact-test fences and refinable vacant-gap fences are retained. -/
theorem PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources
    (P : PhysicalAffinePacking u δ N) (inner outer : Fin N)
    (hNear : immediateNativeAncestor P inner outer)
    (shape : ∀ j, NativePhysicalChartShape (P.center j) (P.scale j) (P.domain j))
    (top : Bool) (hEdge₀ : (shape inner).edge = some top) (hEdge₁ : (shape outer).edge = some top)
    (q : R2) (s : ℕ → ℝ)
    (hA₀ : NativeAffineRootAnchor s (P.center inner) (P.scale inner) q)
    (hA₁ : NativeAffineRootAnchor s (P.center outer) (P.scale outer) q) :
    ∃ (C : CylindricalPackedDiscOrderedFences P inner outer top q s)
      (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ),
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select) (P.center j ∘ C.select)
        (C.width i.1) (P.scale j ∘ C.select) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ C.F i ↔ z = 0 ∨
        ∃ j, points i j = some (compactBoundaryPhysicalOffset top z)) := by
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
  obtain ⟨κ,points,F,hκ,_,hRoles,hRead,hF,hTests⟩ :=
    exists_signed_boundary_common_native_clean_lenses_with_sources top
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
      (hw i.castSucc) (hw i.succ) (hwRad _ _ (by change i.val < i.val+1; omega))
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
    (fun i ↦ (hInner i).comp hκ.tendsto_atTop),?_,(fun i T hT hTF k ↦ hTests i T hT hTF k),?_,?_⟩,
    points,hRoles,hRead⟩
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_signed_boundary_common_native_clean_lenses_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_signed_boundary_common_native_clean_lenses_with_sources

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources
