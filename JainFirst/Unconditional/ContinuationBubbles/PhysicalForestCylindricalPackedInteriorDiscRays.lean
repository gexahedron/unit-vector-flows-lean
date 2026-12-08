module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneRays

/-! A selected native sphere approaching a positive-height marked
coordinate of its actual nearest packed cylindrical disc. The literal
signed parent radius gives physical clearance in the original strip. -/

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

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {P : PhysicalAffinePacking u δ N} {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- Confinement of the full terminal implies confinement of its literal
affine readback on the native domain, including the filled marks. -/
theorem FrozenPayloadOnChart.affine_map_mem_confined
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M} {v : ℂ → M} {S : Set ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v S) {w : ℂ} (hw : w ∈ S) : v w ∈ K := by
  have hDom := T.domain
  have hMap := T.readback
  have hK := T.confined
  generalize he : T.payload = payload at hDom hMap hK
  rw [← hMap hw]
  cases payload with
  | sphere b hn hp => exact hK (w : OnePoint ℂ)
  | disc top hp b hn ha =>
    have hH : w.im ≥ 0 := by
      change S = boundaryHalfPlane at hDom
      rwa [hDom] at hw
    exact hK (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hH).1

/-- At positive normalized height the two actual marked rays at
the original child scale and the fixed fraction of the parent disc
scale are confined and separated on one strict original selection. -/
theorem physical_cylindrical_nearest_packed_interior_disc_native_rays
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner outer : Fin N) (hNear : immediateNativeAncestor P inner outer)
    (hPlane : (hActual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (hActual.shapes.shape outer).edge = some top) {z : ℂ} (hz : 0 < z.im)
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z)) :
    Q.root outer = Q.root inner ∧ z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      let root := Q.root inner
      let s := a (level root) ∘ R.select
      let c (n : ℕ) := P.center inner n-(s n:ℂ)
      let ε (n : ℕ) := |P.scale inner n|
      let ρ (n : ℕ) := (z.im/4)*|P.scale outer n|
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
  have hOuterDom : P.domain outer = boundaryHalfPlane := by
    simpa only [hDisc,compactRootDomain] using (hActual.shapes.shape outer).domain_eq
  have hzDom : z ∈ P.domain outer := by
    rw [hOuterDom]
    exact hz.le
  refine ⟨hRootEq,hzAttach,hzDom,?_⟩
  obtain ⟨τ,χ,hτ,hOrigin,hχ,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Unit)
    P.strict (fun _ ↦ P.scale inner) (fun _ ↦ P.scale_nonzero inner)
  let P' := P.refineOriginal τ hτ
  let Q' := Q.refineOriginal τ hτ
  let R' := R.refineOriginal τ hτ
  let hActual' := hActual.refineOriginal hτ
  let s := a (level (Q'.root inner)) ∘ R'.select
  let b := z.im/4
  let ρ (n : ℕ) := b*|P'.scale outer n|
  let d := if top then -b else b
  have hb : 0 < b := div_pos hz (by norm_num)
  have hbH : b ≤ z.im/2 := by dsimp [b]; linarith
  have hr₀ : Tendsto (P'.scale outer) atTop (𝓝 0) := (hActual'.shapes.anchors.anchor outer).2
  have hAt' : Tendsto (fun n ↦ (P'.center inner n-P'.center outer n)/(P'.scale outer n:ℂ)) atTop (𝓝 z) :=
    hAt.comp hτ.tendsto_atTop
  obtain ⟨hClear,hPar,rParent,hrPar,hOut⟩ := packed_interior_parent_disc_fixed_fraction_readback
    (Q'.terminal outer) (hActual'.maps outer) ((hActual.shapes.shape outer).refine hτ)
    hDisc hr₀ s hz hAt' hb hbH
  have hPlaneDom : P'.domain inner = univ :=
    show P.domain inner = univ from by
      simpa only [hPlane,compactRootDomain] using (hActual.shapes.shape inner).domain_eq
  have hChild (S : Set ℂ) (hS : S = univ)
      (T : FrozenPayloadOnChart (D' (Q'.root inner)) (p (Q'.root inner))
        (lo (Q'.root inner)) (hi (Q'.root inner)) (K (Q'.root inner)) (P'.map inner) S)
      (hRead : NativePhysicalAffineMapReadback u P'.subsequence (P'.center inner)
        (P'.scale inner) (P'.map inner) S (P'.attachment inner)) :
      Tendsto (fun t : ℝ ↦ P'.map inner ((χ ()*t:ℝ):ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
      ∃ rChild : ℝ, ∀ t ≥ rChild,
        Tendsto (fun n ↦ selectedBubbleWindowMap u P'.subsequence s n
          (L (P'.center inner n-(s n:ℂ)+((|P'.scale inner n| * t:ℝ):ℂ))))
          atTop (𝓝 (P'.map inner ((χ ()*t:ℝ):ℂ))) := by
    subst S
    exact packed_interior_child_abs_ray_to_infinity T hRead s (hχ ()) (hSign ())
  obtain ⟨hChildT,rChild,hIn⟩ := hChild _ hPlaneDom (Q'.terminal inner) (hActual'.maps inner)
  have hPConf {w : ℂ} (hw : w ∈ P.domain outer) : P.map outer w ∈ K (Q.root inner) := by
    rw [← hRootEq]
    exact (Q.terminal outer).affine_map_mem_confined hw
  have hLine (t : ℝ) : z+((d*t:ℝ):ℂ) ∈ P.domain outer := by
    rw [hOuterDom]
    change 0 ≤ (z+((d*t:ℝ):ℂ)).im
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hz.le
  have hCConf := (Q'.terminal inner).affine_map_and_mark_confined_when_plane hPlaneDom
  have hρ : ∀ᶠ n in atTop,0 < ρ n := (P'.scale_nonzero outer).mono
    fun _ hn ↦ mul_pos hb (abs_pos.2 hn)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,abs_zero,mul_zero] using hr₀.abs.const_mul b
  have hA : Tendsto (fun n ↦ |P'.scale inner n/P'.scale outer n|) atTop (𝓝 0) :=
    show Tendsto (fun n ↦ |P.scale inner (τ n)/P.scale outer (τ n)|) atTop (𝓝 0) from by
      simpa only [abs_zero,Function.comp_apply] using (hSmall₀.comp hτ.tendsto_atTop).abs
  have hSep : RadialBelow (fun n ↦ |P'.scale inner n|) ρ := by
    have h := hA.div_const b
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change |P'.scale inner n/P'.scale outer n|/b = |P'.scale inner n|/(b*|P'.scale outer n|)
    rw [abs_div,div_div,mul_comm (|P'.scale outer n|) b]
  refine ⟨τ,hτ,hOrigin,hρ,hρ₀,hSep,hClear,⟨?_⟩⟩
  exact ⟨fun t ↦ P.map outer (z+((d*t:ℝ):ℂ)),fun t ↦ P.map inner ((χ ()*t:ℝ):ℂ),
    ⟨hPConf hzDom,hCConf.2⟩,(fun t ↦ hPConf (hLine t)),(fun _ ↦ hCConf.1 _),hPar,hChildT,
    ⟨rParent,hrPar,hOut⟩,⟨rChild,hIn⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.affine_map_mem_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.affine_map_mem_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_cylindrical_nearest_packed_interior_disc_native_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_cylindrical_nearest_packed_interior_disc_native_rays
