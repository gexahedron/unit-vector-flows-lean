module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingWitness
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerGraph
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalCompactChart
import all JainFirst.StripBubble2Separation

/-! Read back the fixed compact native sphere or fixed-brane disc from
a given normalized graph, pinning the actual centre and scale even in
the boundary branch. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}


/-- Actual physical payloads at the supplied scales, without hiding
those scales behind the existential in the ordinary root packet. -/
def CompactSuppliedPhysicalBranches (D' : ContinuationData Ω) (L₀ L₁ : Set X)
    (g : ℕ → ℂ → R2 × X) (p : R2) (A : ℝ) (c : ℕ → ℂ) (ε : ℕ → ℝ) : Prop :=
  (Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
      CompactPhysicalPlaneRoot D' p A g c ε) ∨
    ∃ top : Bool, p.2 = (if top then 1 else 0) ∧
      ∃ r ≥ 0, Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 r) ∧
        CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p A top r g (Complex.re ∘ c) ε

/-- The selected original graph limits yield their genuine finite native
areas and Cayley/infinity marks, at the exact same scales. -/
theorem compact_supplied_physical_branches_of_graph
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω) (p : R2)
    (hData : CompactBubbleLocalDatum u σ a D' p)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hCase : CompactSuppliedGraphCases D' L₀ L₁ (compactSelectedPhysicalGraph u σ a) p c ε)
    {U : Set ℂ} (hMeas : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv p))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A) :
    CompactSuppliedPhysicalBranches D' L₀ L₁ (compactSelectedPhysicalGraph u σ a) p A c ε := by
  let g := compactSelectedPhysicalGraph u σ a
  let e : R2 × X → R2 × Y := Prod.map id ι
  let z₀ := LInv p
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let K := (L '' closedBall z₀ 1) ×ˢ (univ : Set X)
  let w (n : ℕ) := selectedBubbleWindowMap u σ a n
  let d (n : ℕ) := selectedShiftedBubbleDensity u σ a n
  have hw (n : ℕ) := compact_bubble_window_smooth u σ a n
  have hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D' (w n) (L z) :=
    hData.mono fun _ h z hz ↦ (h z hz).1
  have hD : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, d n z = localContinuationDensity D' (w n) (L z) :=
    hData.mono fun _ h z hz ↦ (h z hz).2
  have hBd : ∀ᶠ n in atTop, (∫ z in U, d n z) ≤ A := hA
  have hInt (n : ℕ) : Integrable (d n) := (selected_shifted_bubble_density_control u σ a n).1
  have hNonneg (n : ℕ) (z : ℂ) : 0 ≤ d n z :=
    (selected_shifted_bubble_density_control u σ a n).2.1 z
  have hEmbed : IsEmbedding e := (compact_bubble_graph_embedding (E := E)).isEmbedding
  have hDisc
      (top : Bool)
      (hB : CompactRemovalBraneAt (if top then L₁ else L₀))
      {r : ℝ} (hr : 0 ≤ r)
      (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 r))
      (hΓ : HalfPlaneGraphRescalingLimit e J K
        ({q : R2 | q.2 = (if top then 1 else 0)} ×ˢ (if top then L₁ else L₀)) top r g c ε) :
      CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p A top r g (Complex.re ∘ c) ε := by
    obtain ⟨B,hM,hBL,hC,hLag,hRange⟩ := hB
    let _ := hM
    let _ := hBL
    let _ := hC
    have hClosed : IsClosed (range B.embedding) :=
      (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
    obtain ⟨Γ,hΓs,hΓeq,hΓtrace,hNorm,_,hVal,hJets⟩ := hΓ
    let G := Diffeomorph.refl IG (R2 × X) ∞
    have hCR' : ∀ z ∈ HP, mfderivWithin IC IG Γ HP z Complex.I =
        SmoothAlmostComplexStructure.pullback G J (Γ z)
          (mfderivWithin IC IG Γ HP z (1 : ℂ)) := by
      simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hΓeq
    obtain ⟨hp',hBase,hGconf,hNC,hArea,hBound⟩ :=
      native_boundary_local_graph_readout (D := D') (hΩ).isNondegenerate G
        hEmbed w hw top (isCompact_univ : IsCompact (univ : Set X)) (fun _ ↦ mapsTo_univ _ _)
        hc hε hε₀ hr hGap hEq hΓs hCR' hNorm
        hVal (fun x ↦ hJets x 1)
        d hInt hNonneg hD hMeas hNear hBd
    have hTrace' (z : ℂ) (hz : z.im = 0) :
        Γ z ∈ range (Prod.map (graphBoundaryLine (L z₀).2) B.embedding) := by
      rw [graphProductLabel_range]
      have ht := hΓtrace z hz
      refine ⟨congrArg Prod.snd (hBase z hz.ge),?_⟩
      change (Γ z).2 ∈ B.support
      rw [hRange]
      exact ht.2
    obtain ⟨disc,hd,hPos,hRead,hMass,hMark,_⟩ :=
      fixed_boundary_disc_of_physical_graph (hΩ).isNondegenerate (hΩ).isClosed D'
        compact_bubble_native_embedding hLag hClosed hRange.symm isCompact_univ
        hΓs hBase hΓeq hTrace' hGconf hArea hNC
    refine ⟨Γ,hΓs,hΓeq,hBase,hArea,?_,hVal,hJets⟩
    exact ⟨disc,hd,hPos,hMass.trans_le hBound,hRead,hMass,hMark,
      boundary_bubble_tendsto_infinity_mark disc.val hRead⟩
  dsimp only [CompactSuppliedPhysicalBranches]
  rcases hCase with ⟨hl,hr,Γ,hΓ,hCR,hNorm,_,hVal,hTan,hJets⟩ |
    ⟨hEdge,r,hr,hGap,hΓ⟩ | ⟨hEdge,r,hr,hGap,hΓ⟩
  · let G := Diffeomorph.refl IG (R2 × X) ∞
    have hNC : ∃ x y, Γ x ≠ Γ y := by
      by_contra! h'
      have hConst : e ∘ Γ = fun _ ↦ e (Γ 0) := funext fun x ↦ congrArg e (h' x 0)
      rw [hConst,fderiv_const_apply,norm_zero] at hNorm
      exact zero_ne_one hNorm
    have hCR' : ∀ z, mfderiv IC IG Γ z Complex.I =
        SmoothAlmostComplexStructure.pullback G J (Γ z) (mfderiv IC IG Γ z (1 : ℂ)) := by
      simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hCR
    obtain ⟨s,hNC',hPos,hBound,hRead,hInf,_⟩ :=
      exists_native_interior_sphere_of_local_gauged_plane_limit (D := D') hΩ G
        compact_bubble_native_embedding.isEmbedding compact_bubble_native_embedding.isImmersion.contMDiff
        w hw isCompact_univ hc hε hε₀ hl hr hEq hΓ (fun _ ↦ mem_univ _) hNC hCR'
        (fun z a' ↦ hTan z a')
        d hInt hNonneg hD hMeas hNear hBd
    have hBase (z : ℂ) : (Γ z).1 = L z₀ := by
      have hVal' := (tendstoLocallyUniformlyOn_univ.2 hVal).tendsto_at (mem_univ z)
      have hV := hEmbed.isInducing.tendsto_nhds_iff.2 hVal'
      have h₁ := (continuous_fst.tendsto (Γ z)).comp hV
      have h₂ := (Complex.equivRealProdCLM.continuous.tendsto z₀).comp (tendsto_planeAffine c ε hc hε₀ z)
      exact tendsto_nhds_unique h₁ h₂
    have hArea : IntegrableOn (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ) univ := by
      have hh : (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) = Prod.snd ∘ Γ := funext hRead
      have hi := StripCompactness.integrable_sphere_areaDensity (form := Ω) s
      rw [hh] at hi
      exact hi.integrableOn
    exact Or.inl ⟨hl,hr,Γ,hΓ,hCR,hBase,hArea,⟨s,hNC',hPos,hBound,hRead,hInf⟩,hVal,hJets⟩
  · exact Or.inr ⟨false,hEdge,r,hr,hGap,hDisc false hL hr hGap hΓ⟩
  · exact Or.inr ⟨true,hEdge,r,hr,hGap,hDisc true hU hr hGap hΓ⟩

/-- The signed boundary anchor and a Hofer centre differ by a bounded
multiple of the smaller scale. The full actual offset is recovered
when this smaller scale is divided by its enclosing lens scale. -/
theorem compact_root_anchor_correction_at_supplied_scale
    (top : Bool) {c : ℕ → ℂ} {ε : ℕ → ℝ} {r : ℝ}
    (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 r)) :
    ∃ k : ℂ, Tendsto (fun n ↦ (compactRootLocalAnchor (some top) (c n) - c n) /
      (ε n : ℂ)) atTop (𝓝 k) := by
  let J : ℂ := if top then Complex.I else -Complex.I
  refine ⟨(r : ℂ) * J,?_⟩
  have ht := (Complex.continuous_ofReal.tendsto r).comp hGap
  refine (ht.mul_const J).congr fun n ↦ ?_
  cases top <;> apply Complex.ext <;>
    simp [J,compactRootLocalAnchor,descendantBoundaryAnchor,Complex.div_ofReal_re,
      Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,neg_div]

/-- The actual native chart and every original jet at the fixed
supplied scale; no scale is reselected at the physical root. -/
theorem compact_actual_map_payload_chart_at_supplied_scale
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω) (p : R2) {B : ℝ}
    (hData : CompactBubbleLocalDatum u σ a D' p)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hCase : CompactSuppliedPhysicalBranches D' L₀ L₁ (compactSelectedPhysicalGraph u σ a) p B c ε) :
    ∃ C : CompactChargedPhysicalRootChart u σ a p, C.center = c ∧ C.radius = ε ∧
      (∃ k : ℂ, Tendsto (fun n ↦ (compactRootLocalAnchor C.edge (c n) - c n) / (ε n : ℂ))
        atTop (𝓝 k)) ∧
      Nonempty (FrozenPayloadOnChart D' p L₀ L₁ univ C.physicalMap (compactRootDomain C.edge)) ∧
      NativePhysicalAffineMapReadback u σ (fun n ↦ compactRootPhysicalCenter C.edge (a n) (C.center n))
        (fun n ↦ compactRootSignedScale C.edge (C.radius n)) C.physicalMap (compactRootDomain C.edge) ∅ := by
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let e : R2 × X → R2 × Y := Prod.map id ι
  have he : IsEmbedding e := (compact_bubble_graph_embedding (E := E)).isEmbedding
  have hGraph (n) : selectedWindowGaugedComplexGraph G u σ a n =
      compactSelectedPhysicalGraph u σ a n := rfl
  rcases hCase with ⟨hleft,hright,Γ,hΓ,hCR,_,hArea,hs,hVal,hJets⟩ |
    ⟨top,hp,r,_,hGap,Γ,hΓ,hCR,_,hArea,hd,hVal,hJets⟩
  · have hMass := native_plane_rescaling_compact_footprints G (hΩ).isNondegenerate D'
      u σ a hc hε hε₀ hleft hright hData hΓ
      (by simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hCR)
      he hVal (fun q ↦ hJets q 1)
    simp only [CompactPhysicalSphereAt] at hs
    obtain ⟨s,hNC,hsPos,_,hRead,hMark⟩ := hs
    have hRead' : (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) = Prod.snd ∘ Γ := funext hRead
    have hPos : 0 < ∫ z in (univ : Set ℂ), boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ z := by
      rw [setIntegral_univ,← hRead']
      exact hsPos
    let C : CompactChargedPhysicalRootChart u σ a p :=
      { edge := none
        center := c
        radius := ε
        physicalMap := Prod.snd ∘ Γ
        correct_edge := fun _ h ↦ by cases h
        center_tendsto := hc
        radius_pos := hε
        radius_tendsto := hε₀
        area_integrable := hArea
        area_pos := hPos
        physical_mass := fun hA hAS ↦ hMass _ hA hAS }
    refine ⟨C,rfl,rfl,?_,⟨⟨⟨.sphere s hNC hsPos,fun _ ↦ mem_univ _,rfl,fun z _ ↦ hRead z,?_,hMark⟩⟩,?_⟩⟩
    · exact ⟨0,by simpa only [C,compactRootLocalAnchor,sub_self,zero_div] using tendsto_const_nhds⟩
    · change s.area Ω = ∫ z in (univ : Set ℂ), boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ z
      rw [setIntegral_univ,← hRead']
      rfl
    · have hT : NativeTrimmedFootprintReadback u σ
          (fun n ↦ compactRootPhysicalCenter C.edge (a n) (C.center n))
          (fun n ↦ compactRootSignedScale C.edge (C.radius n))
          C.physicalMap (compactRootDomain C.edge) ∅ :=
        NativeTrimmedFootprintReadback.of_full (fun A hA hAS ↦ C.physical_mass hA hAS)
      apply native_selected_chart_actual_map_readback G he u σ a c ε none ∅ (Γ := Γ) hT
      · exact hΓ.contMDiffOn
      · simpa only [hGraph,compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,Finset.coe_empty,sdiff_empty] using hVal.tendstoLocallyUniformlyOn
      · intro p k
        simpa only [hGraph,compactRootDomain,compactRootLocalAnchor,compactRootSignedScale,reduceCtorEq,ite_false,Finset.coe_empty,sdiff_empty,univ_inter,iteratedFDerivWithin_univ]
          using hJets p k
  · have hMass := native_boundary_rescaling_compact_footprints G (hΩ).isNondegenerate D'
      u σ a top hc hε hε₀ hGap hData hΓ
      (by simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hCR)
      he hVal (fun q ↦ hJets q 1)
    simp only [CompactPhysicalDiscAt] at hd
    obtain ⟨disc,hNC,hDiscPos,_,hRead,hDiscArea,_,hMark⟩ := hd
    have hPos : 0 < ∫ z in boundaryHalfPlane,
        boundaryAreaDensity Ω (Prod.snd ∘ Γ) boundaryHalfPlane z := hDiscArea ▸ hDiscPos
    let C : CompactChargedPhysicalRootChart u σ a p :=
      { edge := some top
        center := c
        radius := ε
        physicalMap := Prod.snd ∘ Γ
        correct_edge := fun t h ↦ by cases h; exact hp
        center_tendsto := hc
        radius_pos := hε
        radius_tendsto := hε₀
        area_integrable := hArea
        area_pos := hPos
        physical_mass := by
          intro A hA hAS
          have hNative := hMass A hA hAS
          cases top <;> simpa [compactRootPhysicalCenter,compactRootLocalAnchor,compactRootSignedScale,
            descendantBoundaryAnchor,compactRootDomain,Function.comp_def,G] using hNative }
    refine ⟨C,rfl,rfl,compact_root_anchor_correction_at_supplied_scale top hGap,⟨⟨⟨.disc top hp disc hNC hDiscPos,fun _ _ ↦ mem_univ _,rfl,hRead,hDiscArea,hMark⟩⟩,?_⟩⟩
    have hT : NativeTrimmedFootprintReadback u σ
        (fun n ↦ compactRootPhysicalCenter C.edge (a n) (C.center n))
        (fun n ↦ compactRootSignedScale C.edge (C.radius n))
        C.physicalMap (compactRootDomain C.edge) ∅ :=
      NativeTrimmedFootprintReadback.of_full (fun A hA hAS ↦ C.physical_mass hA hAS)
    have hA (n : ℕ) : boundaryAffine top (c n).re (ε n) =
        StableExtraction.planeRescale (compactRootLocalAnchor (some top) (c n))
          (compactRootSignedScale (some top) (ε n)) := by
      cases top <;> simp [boundaryAffine_eq_signed_planeRescale,compactRootLocalAnchor,
        descendantBoundaryAnchor,compactRootSignedScale]
    apply native_selected_chart_actual_map_readback G he u σ a c ε (some top) ∅ (Γ := Γ) hT
    · exact hΓ.mono sdiff_subset
    · simpa only [hGraph,compactRootDomain,Finset.coe_empty,sdiff_empty,Function.comp_apply,hA] using hVal
    · intro p k
      simpa only [hGraph,compactRootDomain,Finset.coe_empty,sdiff_empty,Function.comp_apply,hA] using hJets p k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_supplied_physical_branches_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_supplied_physical_branches_of_graph

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_root_anchor_correction_at_supplied_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_root_anchor_correction_at_supplied_scale

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_map_payload_chart_at_supplied_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_map_payload_chart_at_supplied_scale
