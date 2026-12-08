module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalOrder
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands

/-! Native sphere-to-nearest-plane endpoint rays for the moving
cylindrical forest. The physical selection, root, finite mark, and
both packed maps are unchanged. This module uses no energy callback. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

local notation "L" => Complex.equivRealProdCLM
local notation "R2" => (ℝ × ℝ)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

/-- The actual cleared outer ball about a child centre, at the literal
absolute parent radius. Both normalized distances of the packed plane
to the original strip edges tend to infinity. A real selected shift
does not change either physical height. -/
theorem native_plane_parent_clears_actual_child_ball
    {J : Type*} {c : J → ℕ → ℂ} {r : J → ℕ → ℝ} {Z : J → Finset ℂ} {i j : J}
    (hParent : NativeAffineParent c r Z i j) (hPlane : NativePlaneClearance (c j) (r j))
    (hr : ∀ᶠ n in atTop,r j n ≠ 0) (s : ℕ → ℝ) :
    ∀ᶠ n in atTop, ball (c i n-(s n:ℂ)) |r j n| ⊆ OpenC := by
  obtain ⟨C,_,hDist⟩ := nativeAffineParent_eventual_distance hParent hr
  filter_upwards [hDist,hr,hPlane.1.eventually_ge_atTop (C+2),
    hPlane.2.eventually_ge_atTop (C+2)] with n hDistance hNonzero hBelow hAbove
  have hρn : 0 < |r j n| := abs_pos.2 hNonzero
  have hB := (le_div_iff₀ hρn).1 hBelow
  have hA := (le_div_iff₀ hρn).1 hAbove
  change (C+2)*|r j n| ≤ (c j n).im at hB
  change (C+2)*|r j n| ≤ 1 - (c j n).im at hA
  intro q hq
  have hqD : ‖q - (c i n-(s n:ℂ))‖ < |r j n| := by
    simpa only [mem_ball,dist_eq_norm] using hq
  have hqI : |q.im-(c i n).im| < |r j n| := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm (q-(c i n-(s n:ℂ)))).trans_lt hqD
  have hIO : |(c i n).im-(c j n).im| ≤ C*|r j n| := by
    rw [dist_eq_norm] at hDistance
    exact (Complex.abs_im_le_norm (c i n-c j n)).trans hDistance
  obtain ⟨hL,hU⟩ := abs_lt.1 hqI
  obtain ⟨hV,hW⟩ := abs_le.1 hIO
  change q.im ∈ Ioo (0:ℝ) 1
  exact ⟨by linarith only [hL,hV,hB,hρn,add_mul C 2 |r j n|],
    by linarith only [hU,hW,hA,hρn,add_mul C 2 |r j n|]⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {P : PhysicalAffinePacking u δ N} {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- For an actual packed plane, confinement includes the entire literal
filled affine map and its own mark at infinity. -/
theorem FrozenPayloadOnChart.affine_map_and_mark_confined_when_plane
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M} {v : ℂ → M} {S : Set ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v S) (hS : S = univ) :
    (∀ z, v z ∈ K) ∧ T.payload.attachmentValue ∈ K := by
  subst S
  have hDom := T.domain
  have hMap := T.readback
  have hK := T.confined
  generalize he : T.payload = payload at hDom hMap hK ⊢
  cases payload with
  | sphere b hn hp =>
    refine ⟨fun z ↦ ?_,hK OnePoint.infty⟩
    rw [← hMap (mem_univ z)]
    exact hK (z : OnePoint ℂ)
  | disc top hp b hn ha =>
    have hN : (-Complex.I) ∈ boundaryHalfPlane := by
      change (univ : Set ℂ) = boundaryHalfPlane at hDom
      rw [← hDom]
      exact mem_univ _
    change 0 ≤ (-Complex.I).im at hN
    norm_num at hN

/-- The selected native endpoints at their own positive physical
widths and on the same original clock. This is data for the analytic
interior gap proof, not an assumption that the marks match. -/
structure NativePackedPlaneInteriorRays (v : ℕ → R2 → M) (c : ℕ → ℂ)
    (ε ρ : ℕ → ℝ) (K : Set M) (x y : M) where
  parent : ℝ → M
  child : ℝ → M
  marks : x ∈ K ∧ y ∈ K
  parent_mem : ∀ t, parent t ∈ K
  child_mem : ∀ t, child t ∈ K
  parent_limit : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)
  child_limit : Tendsto child atTop (𝓝 y)
  outer : ∃ b > 0, ∀ t ∈ Ioo 0 b,
    Tendsto (fun n ↦ v n (L (c n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t))
  inner : ∃ a : ℝ, ∀ t ≥ a,
    Tendsto (fun n ↦ v n (L (c n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t))

/-- Actual nearest packed planes yield their two confined original
marked rays at the correct literal signed widths. The true common root
is proved from the original ordered levels and physical anchor limits. -/
theorem physical_cylindrical_nearest_packed_planes_native_rays
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner outer : Fin N) (hNear : immediateNativeAncestor P inner outer)
    (hPlane : (hActual.shapes.shape inner).edge = none)
    (hOuterPlane : (hActual.shapes.shape outer).edge = none) {z : ℂ}
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z)) :
    Q.root outer = Q.root inner ∧ z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      let root := Q.root inner
      let s := a (level root) ∘ R.select
      let c (n : ℕ) := P.center inner n-(s n:ℂ)
      let ε (n : ℕ) := |P.scale inner n|
      let ρ (n : ℕ) := |P.scale outer n|
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
        (∀ᶠ n in atTop,0 < ρ (τ n)) ∧ Tendsto (ρ ∘ τ) atTop (𝓝 0) ∧
        RadialBelow (ε ∘ τ) (ρ ∘ τ) ∧
        (∀ᶠ n in atTop,ball (c (τ n)) (ρ (τ n)) ⊆ OpenC) ∧
        Nonempty (NativePackedPlaneInteriorRays (selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ))
          (c ∘ τ) (ε ∘ τ) (ρ ∘ τ) (K root) (P.map outer z) (Q.terminal inner).payload.attachmentValue) := by
  obtain ⟨z₀,hz₀,hAt₀,hSmall₀⟩ := hNear.1
  have hRootEq : Q.root outer = Q.root inner :=
    hActual.shapes.anchors.root_eq_of_relative hOrder hUnique hAt hSmall₀
  have hzAttach : z ∈ P.attachment outer := (native_attachment_coordinate_unique P hAt₀ hAt) ▸ hz₀
  have hOuterDom : P.domain outer = univ := by
    simpa only [hOuterPlane,compactRootDomain] using (hActual.shapes.shape outer).domain_eq
  have hzDom : z ∈ P.domain outer := by rw [hOuterDom]; exact mem_univ _
  refine ⟨hRootEq,hzAttach,hzDom,?_⟩
  let idx (b : Bool) := if b then outer else inner
  obtain ⟨τ,χ,hτ,hOrigin,hχ,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Bool)
    P.strict (fun b ↦ P.scale (idx b)) (fun b ↦ P.scale_nonzero (idx b))
  let P' := P.refineOriginal τ hτ
  let Q' := Q.refineOriginal τ hτ
  let R' := R.refineOriginal τ hτ
  let hActual' := hActual.refineOriginal hτ
  let s := a (level (Q'.root inner)) ∘ R'.select
  let ρ (n : ℕ) := |P'.scale outer n|
  have hAt' : Tendsto (fun n ↦ (P'.center inner n-P'.center outer n)/(P'.scale outer n:ℂ)) atTop (𝓝 z) :=
    hAt.comp hτ.tendsto_atTop
  have hRatio : Tendsto (fun n ↦ ρ n/P'.scale outer n) atTop (𝓝 (χ true)) := by
    apply tendsto_const_nhds.congr'
    have hSignOut : ∀ᶠ n in atTop, ρ n = χ true * P'.scale outer n := by
      change ∀ᶠ n in atTop, |P.scale outer (τ n)| = χ true * P.scale outer (τ n)
      simpa only [idx,ite_true] using hSign true
    filter_upwards [hSignOut,P'.scale_nonzero outer] with n hn hNZ
    rw [hn,mul_div_cancel_right₀ _ hNZ]
  have hNZ : χ true ≠ 0 := by rcases hχ true with h | h <;> simp [h]
  have hzI : z ∈ interior (P'.domain outer) := by
    rw [show P'.domain outer = P.domain outer from rfl,hOuterDom,interior_univ]
    exact mem_univ _
  obtain ⟨hPar,rParent,hrPar,hOut⟩ := packed_interior_parent_fractional_ray_to_filled_mark
    (Q'.terminal outer) (hActual'.maps outer) (P'.scale_nonzero outer) s hNZ hzI hAt' hRatio
  have hNear' := (immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear
  have hClearance := ((hActual.shapes.shape outer).refine hτ).planeClearance hOuterPlane
  have hClear := native_plane_parent_clears_actual_child_ball hNear'.1 hClearance (P'.scale_nonzero outer) s
  have hPlaneDom : P'.domain inner = univ :=
    show P.domain inner = univ from by
      simpa only [hPlane,compactRootDomain] using (hActual.shapes.shape inner).domain_eq
  have hChild (S : Set ℂ) (hS : S = univ)
      (T : FrozenPayloadOnChart (D' (Q'.root inner)) (p (Q'.root inner))
        (lo (Q'.root inner)) (hi (Q'.root inner)) (K (Q'.root inner)) (P'.map inner) S)
      (hRead : NativePhysicalAffineMapReadback u P'.subsequence (P'.center inner)
        (P'.scale inner) (P'.map inner) S (P'.attachment inner)) :
      Tendsto (fun t : ℝ ↦ P'.map inner ((χ false*t:ℝ):ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
      ∃ rChild : ℝ, ∀ t ≥ rChild,
        Tendsto (fun n ↦ selectedBubbleWindowMap u P'.subsequence s n
          (L (P'.center inner n-(s n:ℂ)+((|P'.scale inner n| * t:ℝ):ℂ))))
          atTop (𝓝 (P'.map inner ((χ false*t:ℝ):ℂ))) := by
    subst S
    have hs : ∀ᶠ n in atTop, |P'.scale inner n| = χ false * P'.scale inner n :=
      show ∀ᶠ n in atTop, |P.scale inner (τ n)| = χ false * P.scale inner (τ n) from by
        simpa only [idx,Bool.false_eq_true,ite_false] using hSign false
    exact packed_interior_child_abs_ray_to_infinity T hRead s (hχ false) hs
  obtain ⟨hChildT,rChild,hIn⟩ := hChild _ hPlaneDom (Q'.terminal inner) (hActual'.maps inner)
  have hPConf (w : ℂ) : P.map outer w ∈ K (Q.root inner) := by
    rw [← hRootEq]
    exact ((Q.terminal outer).affine_map_and_mark_confined_when_plane hOuterDom).1 w
  have hCConf := (Q'.terminal inner).affine_map_and_mark_confined_when_plane hPlaneDom
  have hρ : ∀ᶠ n in atTop,0 < ρ n := (P'.scale_nonzero outer).mono fun _ hn ↦ abs_pos.2 hn
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,abs_zero] using (hActual'.shapes.anchors.anchor outer).2.abs
  have hSep : RadialBelow (fun n ↦ |P'.scale inner n|) ρ := by
    have hA : Tendsto (fun n ↦ |P.scale inner (τ n)/P.scale outer (τ n)|) atTop (𝓝 0) := by
      simpa only [abs_zero,Function.comp_apply] using (hSmall₀.comp hτ.tendsto_atTop).abs
    refine hA.congr fun n ↦ ?_
    show |P.scale inner (τ n)/P.scale outer (τ n)| = |P.scale inner (τ n)|/|P.scale outer (τ n)|
    exact abs_div _ _
  refine ⟨τ,hτ,hOrigin,hρ,hρ₀,hSep,hClear,⟨?_⟩⟩
  exact ⟨fun t ↦ P.map outer (z+((χ true*t:ℝ):ℂ)),fun t ↦ P.map inner ((χ false*t:ℝ):ℂ),
    ⟨hPConf z,hCConf.2⟩,(fun _ ↦ hPConf _),(fun _ ↦ hCConf.1 _),hPar,hChildT,
    ⟨rParent,hrPar,hOut⟩,⟨rChild,hIn⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_plane_parent_clears_actual_child_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_plane_parent_clears_actual_child_ball

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.affine_map_and_mark_confined_when_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.affine_map_and_mark_confined_when_plane

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_cylindrical_nearest_packed_planes_native_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_cylindrical_nearest_packed_planes_native_rays
