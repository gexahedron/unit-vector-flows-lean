module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingNative
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected

/-! Compact native root chart with its same terminal object, exact Cayley
or affine readback, and original marked value kept as data. -/


@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness Floer.V4 ContinuationCentralEquationPassage StripCompactness
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- An actual native compact root supplies the correctly signed physical
chart and positive area computed from that very curve. No auxiliary
mass estimate or unproved chart-clearance premise is used. -/
theorem compact_packing_root_actual_map_payload_chart
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω) (p : R2) {B : ℝ}
    (hData : CompactBubbleLocalDatum u σ a D' p)
    (hRoot : CompactPhysicalPackingRoot D' L₀ L₁ (compactSelectedPhysicalGraph u σ a) p B) :
    ∃ C : CompactChargedPhysicalRootChart u σ a p,
      Nonempty (FrozenPayloadOnChart D' p L₀ L₁ univ C.physicalMap (compactRootDomain C.edge)) ∧
      NativePhysicalAffineMapReadback u σ (fun n ↦ compactRootPhysicalCenter C.edge (a n) (C.center n))
        (fun n ↦ compactRootSignedScale C.edge (C.radius n)) C.physicalMap (compactRootDomain C.edge) ∅ := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := hRoot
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
    refine ⟨C,⟨⟨⟨.sphere s hNC hsPos,fun _ ↦ mem_univ _,rfl,fun z _ ↦ hRead z,?_,hMark⟩⟩,?_⟩⟩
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
    refine ⟨C,⟨⟨⟨.disc top hp disc hNC hDiscPos,fun _ _ ↦ mem_univ _,rfl,hRead,hDiscArea,hMark⟩⟩,?_⟩⟩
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_packing_root_actual_map_payload_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_packing_root_actual_map_payload_chart
