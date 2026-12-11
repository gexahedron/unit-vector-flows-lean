module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroRays
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedFences
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootFences

/-! Actual old-point provenance at a mixed sphere-to-disc clearance.
The existing mixed-site constructor is retained together with the literal
old-chart roles and physical finite-set membership on its selected clock.
A second signed finite set is the exact transformed physical set; it does
not add the boundary projection as an artificial extra exception. -/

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
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

private theorem exists_packed_mixed_projected_signed_fences_with_sources
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {A : Type} [Fintype A] (top : Bool) (d : A → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n)
    (hInner : ∀ i, Tendsto (fun n ↦ P.scale inner n/d i n) atTop (𝓝 0))
    (hAnc : ∀ i j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n:ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d i n/P.scale j n) atTop (𝓝 0))
    (c' : ℕ → ℂ) (ℓ : A → ℂ)
    (hDrift : ∀ i, Tendsto (fun n ↦ (c' n-P.center inner n)/(d i n : ℂ)) atTop (𝓝 (ℓ i))) :
    ∃ (τ : ℕ → ℕ) (points : A → Fin N → Option ℂ) (F₀ F G : A → Finset ℂ),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d i ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ F₀ i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      (∀ i, (F i : Set ℂ) ⊆ HP) ∧ (∀ i, (0 : ℂ) ∈ F i) ∧
      (∀ i z, z ∈ HP → z ∉ F i → compactBoundaryPhysicalOffset top z+ℓ i ∉ F₀ i) ∧
      (∀ i T, IsCompact T → Disjoint T (F₀ i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      (∀ i T, IsCompact T → T ⊆ HP \ (F i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (c' (τ n)) (if top then -d i (τ n) else d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      (∀ i z, z ∈ G i ↔ z ∈ HP ∧ compactBoundaryPhysicalOffset top z+ℓ i ∈ F₀ i) ∧
      ∀ i T, IsCompact T → T ⊆ HP \ (G i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (c' (τ n)) (if top then -d i (τ n) else d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  classical
  obtain ⟨τ,points,F₀,hτ,hστ,hSources,hF₀,hAvoid⟩ := exists_interior_common_finite_old_fences_with_sources
    P.center P.scale P.domain P.attachment inner d hd P.scale_nonzero P.domain_closed
    hInner (P.pair inner) hAnc P.strict
  let G (i : A) := ((F₀ i).image (fun x ↦ compactBoundaryPhysicalOffset top (x-ℓ i))).filter
    (fun x ↦ x ∈ HP)
  let F (i : A) := (insert 0 ((F₀ i).image (fun x ↦ compactBoundaryPhysicalOffset top (x-ℓ i)))).filter
    (fun x ↦ x ∈ HP)
  have hz : (0 : ℂ) ∈ HP := by change 0 ≤ (0 : ℂ).im; simp
  have hG (i : A) (z : ℂ) :
      z ∈ G i ↔ z ∈ HP ∧ compactBoundaryPhysicalOffset top z+ℓ i ∈ F₀ i := by
    constructor
    · intro h
      obtain ⟨hImage,hHP⟩ := Finset.mem_filter.1 h
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.1 hImage
      refine ⟨hHP,?_⟩
      have hEq : compactBoundaryPhysicalOffset top z+ℓ i = x := by
        rw [← hxz,compact_boundary_physical_offset_involutive top,sub_add_cancel]
      rwa [hEq]
    · rintro ⟨hHP,hRaw⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_,hRaw,?_⟩,hHP⟩
      rw [add_sub_cancel_right,compact_boundary_physical_offset_involutive top]
  have hGF (i : A) : G i ⊆ F i := by
    intro z h
    obtain ⟨hImage,hHP⟩ := Finset.mem_filter.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hImage,hHP⟩
  have hAway (i : A) (z : ℂ) (hHP : z ∈ HP) (hNot : z ∉ F i) :
      compactBoundaryPhysicalOffset top z+ℓ i ∉ F₀ i := by
    intro hRaw
    exact hNot (hGF i ((hG i z).2 ⟨hHP,hRaw⟩))
  have hGood (i : A) (T : Set ℂ) (hT : IsCompact T) (hTP : T ⊆ HP \ (G i : Set ℂ))
      (m : ℕ) : ∀ᶠ n in atTop,
      Disjoint (physicalBubbleFootprint (c' (τ n)) (if top then -d i (τ n) else d i (τ n)) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
    let f (z : ℂ) := compactBoundaryPhysicalOffset top z + ℓ i
    have hf : Continuous f := by
      have hc : Continuous (compactBoundaryPhysicalOffset top) := by
        cases top
        · exact continuous_id
        · exact continuous_neg
      exact hc.add_const _
    have hXF : f '' T ⊆ (F₀ i : Set ℂ)ᶜ := by
      rintro _ ⟨z,hzT,rfl⟩ hRaw
      exact (hTP hzT).2 ((hG i z).2 ⟨(hTP hzT).1,hRaw⟩)
    obtain ⟨η,hη,hηF⟩ := (hT.image hf).exists_cthickening_subset_open
      (F₀ i).finite_toSet.isClosed.isOpen_compl hXF
    have hdLim : Tendsto (fun n ↦ ‖(c' (τ n)-P.center inner (τ n))/(d i (τ n):ℂ)-ℓ i‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,norm_zero] using
        (((hDrift i).comp hτ.tendsto_atTop).sub_const (ℓ i)).norm
    have hK := (hT.image hf).cthickening (r := η)
    filter_upwards [hAvoid i _ hK (Set.disjoint_left.2 fun _ hx hF ↦ hηF hx hF) m,
      hdLim.eventually (Iio_mem_nhds hη)] with n hDis hn
    exact hDis.mono_left (moving_root_projected_footprint_subset_thickening top (hd i (τ n))
      (T := T) (ℓ := ℓ i) hn.le)
  refine ⟨τ,points,F₀,F,G,hτ,hστ,hSources,hF₀,
    (fun i _ hx ↦ (Finset.mem_filter.1 hx).2),
    (fun _ ↦ Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _,hz⟩),
    hAway,hAvoid,?_,hG,hGood⟩
  intro i T hT hTP m
  exact hGood i T hT (fun _ hzT ↦ ⟨(hTP hzT).1,fun hGz ↦ (hTP hzT).2 (hGF i hGz)⟩) m

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E₀ : Type} [Fintype E₀] [DecidableEq E₀] {edge : E₀}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD

/-- Construct the actual zero-height mixed site together with the exact
old-chart sources of its physical exclusions. The additional signed set
is the transformed physical set itself, so its membership at the boundary
projection is proved from actual old points rather than inserted by fiat.
Every fence uses the same original maps and the same final Z.select. -/
theorem cylindrical_actual_packed_mixed_zero_site_with_sources
    {D₀ : ContinuationData Ω} {lower₀ upper₀ : ChordInterval → Set Target}
    {i₀ o₀ : C(ChordInterval,Target)}
    {u₀ : ℕ → ContinuationStrip D₀ lower₀ upper₀ i₀ o₀}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {δ₀ δ₁ : ℝ} {N₀ N₁ L₀ : ℕ} {P₀ : PhysicalAffinePacking u₀ δ₀ N₀} {P₁ : PhysicalAffinePacking u₀ δ₁ N₁}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (Q₁ : FrozenPayloadPackingTrimmed D' p lo hi K' P₁) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q₁)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner parent : Fin N₁) {top : Bool}
    (hPlane : (hActual.shapes.shape inner).edge = none)
    (hEdge : (hActual.shapes.shape parent).edge = some top)
    (hParent : immediateNativeAncestor P₁ inner parent) {z : ℂ} (hz : z.im = 0)
    (hRelative : Tendsto (fun n ↦ (P₁.center inner n-P₁.center parent n)/(P₁.scale parent n:ℂ)) atTop (𝓝 z)) :
    Q₁.root parent = Q₁.root inner ∧
      ∃ (Z : NativePackedMixedZeroSite P₁ inner parent
        (a (level (Q₁.root inner)) ∘ R.select) (p (Q₁.root inner)) top z)
        (points : Fin N₁ → Option ℂ) (F : Finset ℂ),
        (∀ j, IntermediateLensOldChart (P₁.center inner ∘ Z.select) (P₁.center j ∘ Z.select)
          (Z.clearance ∘ Z.select) (P₁.scale j ∘ Z.select) (P₁.attachment j) (points j)) ∧
        (∀ w, w ∈ Z.physical_excluded ↔ w = 0 ∨ ∃ j, points j = some w) ∧
        (∀ w, w ∈ F ↔ w ∈ HP ∧
          compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded) ∧
        ∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint
            (cylindricalComparableCentre top (a (level (Q₁.root inner)) ∘ R.select) Z.center (Z.select n))
            (cylindricalComparableScale top Z.clearance (Z.select n)) T)
            (oldNativeTrimUnion P₁.center P₁.scale P₁.domain P₁.attachment (Z.select n) m) := by
  obtain ⟨w,hw,hAt,hRel⟩ := hParent.1
  have hRoot : Q₁.root parent = Q₁.root inner :=
    hActual.shapes.anchors.root_eq_of_relative hOrder hUnique hRelative hRel
  have hzA : z ∈ P₁.attachment parent := (native_attachment_coordinate_unique P₁ hAt hRelative) ▸ hw
  have hzD : z ∈ P₁.domain parent := by
    rw [(hActual.shapes.shape parent).domain_eq,hEdge]
    exact hz.ge
  obtain ⟨c,d,hC,hc,hSide,hd,hd₀,hClear,hIn,hOut,hAnc⟩ := cylindrical_actual_real_parent_clearance
    hActual hPlane hEdge hParent hz hRelative
  let s := a (level (Q₁.root inner)) ∘ R.select
  let q := p (Q₁.root inner)
  let c' := cylindricalComparableCentre top s c
  let ℓ := if top then Complex.I else -Complex.I
  have hEq (n : ℕ) : P₁.center inner n = (s n:ℂ)+c n := congrFun hC n
  have hAbs : Tendsto (fun n ↦ d n / |P₁.scale parent n|) atTop (𝓝 0) := by
    have hh := hOut.abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by rw [abs_div,abs_of_pos (hd n)]
  have hAttach : Tendsto (fun n ↦ ((s n:ℂ)+c n-P₁.center parent n)/(P₁.scale parent n:ℂ))
      atTop (𝓝 z) :=
    hRelative.congr fun n ↦ congrArg (fun w : ℂ ↦ (w-P₁.center parent n)/(P₁.scale parent n:ℂ)) (hEq n)
  obtain ⟨hInner,hOuter⟩ := native_clearance_bridge_inner_and_outer_coordinates top s
    (hActual.shapes.shape parent) hEdge hd hClear hAbs hAttach
  have hClearAbs : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P₁.center inner n) := by
    filter_upwards [hClear] with n hn
    rw [hEq n,hn]
    cases top <;> simp [cylindricalSphereClearance,Complex.add_im]
  have hSelf : Tendsto (fun n ↦ d n/d n) atTop (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (hd n).ne').symm
  have hProjEq (n : ℕ) : originalMovingRootProjectedCentre top q s (P₁.center inner) n = c' n := by
    rw [original_moving_root_projected_centre_eq_comparable top q hSide]
    have he : (fun n ↦ P₁.center inner n-(s n:ℂ)) = c := by
      funext n
      rw [hEq n]
      abel
    rw [he]
  have hDrift : Tendsto (fun n ↦ (c' n-P₁.center inner n)/(d n:ℂ)) atTop (𝓝 ℓ) := by
    have hh := original_moving_root_projected_centre_drift top q hSide s (P₁.center inner) hd hClearAbs hSelf
    rw [Complex.ofReal_one,mul_one] at hh
    exact hh.congr fun n ↦ by rw [hProjEq]
  obtain ⟨τ,points,F₀,F,G,hτ,hOriginal,hSources,hF₀Source,hF,hF0,hOff,hOld,hSigned,hG,hGood⟩ :=
    exists_packed_mixed_projected_signed_fences_with_sources P₁ inner top (fun _ : Unit ↦ d)
      (fun _ ↦ hd) (fun _ ↦ hIn) (fun _ ↦ hAnc) c' (fun _ ↦ ℓ) (fun _ ↦ hDrift)
  have hτT := hτ.tendsto_atTop
  obtain ⟨κ,χ,hκ,_,hχ,hOrient⟩ := exists_common_native_plane_scale_orientation (ι := Unit)
    hOriginal (fun _ ↦ P₁.scale inner ∘ τ) (fun _ ↦ hτT.eventually (P₁.scale_nonzero inner))
  have hκT := hκ.tendsto_atTop
  have hNZ : ∀ᶠ n in atTop,P₁.scale inner (τ (κ n)) ≠ 0 ∧ P₁.scale parent (τ (κ n)) ≠ 0 :=
    (hτT.comp hκT).eventually ((P₁.scale_nonzero inner).and (P₁.scale_nonzero parent))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hNZ
  let ν (n : ℕ) := n+m
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  let sel := τ ∘ κ ∘ ν
  have hSel : StrictMono sel := hτ.comp (hκ.comp hν)
  have hParentSign : ∀ᶠ n in atTop,(if top then -|P₁.scale parent n| else |P₁.scale parent n|) =
      P₁.scale parent n := by
    filter_upwards [(hActual.shapes.shape parent).signedEdge top hEdge] with n hn
    cases top
    · simp [abs_of_pos hn]
    · simp [abs_of_neg hn]
  let Z : NativePackedMixedZeroSite P₁ inner parent s q top z := {
    center := c, center_eq := hEq, anchored := hc, side := hSide, clearance := d,
    clearance_pos := hd, clearance_zero := hd₀, literal_clearance := hClear,
    sphere_lt_clearance := hIn, clearance_lt_parent := hOut,
    parent_zero := (hActual.shapes.anchors.anchor parent).2, parent_sign := hParentSign,
    attach := hzA, domain := hzD, inner_coordinate := hInner, outer_coordinate := hOuter,
    ancestor_rates := hAnc, projected_drift := hDrift, select := sel, strict := hSel,
    original_strict := P₁.strict.comp hSel,
    child_nonzero := fun n ↦ (hm (ν n) (by dsimp [ν]; omega)).1,
    parent_nonzero := fun n ↦ (hm (ν n) (by dsimp [ν]; omega)).2,
    child_orientation := χ (), child_orientation_value := hχ (),
    child_sign := hν.tendsto_atTop.eventually (hOrient ()),
    physical_excluded := F₀ (), signed_excluded := F (),
    physical_excluded_zero := (hF₀Source () 0).2 (Or.inl rfl), signed_excluded_subset := hF (), signed_excluded_zero := hF0 (),
    signed_off := fun w hw ↦ hOff () w hw.1 hw.2,
    physical_fences := fun T hT hTF k ↦ (hκT.comp hν.tendsto_atTop).eventually (hOld () T hT hTF k),
    signed_fences := fun T hT hTF k ↦ (hκT.comp hν.tendsto_atTop).eventually (hSigned () T hT hTF k)
  }
  refine ⟨hRoot,Z,points (),G (),?_,hF₀Source (),hG (),?_⟩
  · intro j
    exact (hSources () j).refine (hκ.comp hν)
  · intro T hT hTF k
    exact (hκT.comp hν.tendsto_atTop).eventually (hGood () T hT hTF k)

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_zero_site_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_zero_site_with_sources
