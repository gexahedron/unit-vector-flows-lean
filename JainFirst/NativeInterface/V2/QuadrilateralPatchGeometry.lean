module

public import JainFirst.NativeInterface.V2.QuadrilateralComponentCoverage
public import JainFirst.NativeInterface.V2.NormalizedRepresentativeGeometry
import all JainFirst.NativeInterface.V2.QuadrilateralComponentCoverage
import all JainFirst.NativeInterface.V2.CommonOutputSewingPatch
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Local geometry of the actual quadrilateral patches in every representative. -/

open Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

private theorem quadrilateralBasePatch_mapsTo {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2)
    (p : SewingParameters 1 0) (hp : SewingPositive p) :
    let C := quadrilateralBasePatch s Z v
    MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface := by
  fin_cases s
  · exact oneNodeSewingPatch_mapsTo _ _ v hp
  · exact (secondInputSewingPatch_positive_fibre _ _ v p hp).2.2.2

private theorem quadrilateralBasePatch_thin_subset {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) :
    (quadrilateralBasePatch s Z v).thin ⊆ (quadrilateralBasePatch s Z v).region := by
  fin_cases s
  · exact oneNodeSewingPatch_thin_subset_region _ _ v
  · exact secondInputSewingPatch_thin_subset_region _ _ v

private theorem quadrilateralBasePatch_nodal_region {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2)
    (p : SewingParameters 1 0) (hp : SewingNodal p) {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    (p, z) ∈ (quadrilateralBasePatch s Z v).region := by
  fin_cases s
  · exact oneNodeSewingPatch_nodal_region _ _ v hp z hz
  · exact secondInputSewingPatch_nodal_region _ _ v hp hz

private theorem quadrilateralBasePatch_isOpen_region {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ | w.2 ∈ normalizedTriangle.surface} |
      w.val ∈ (quadrilateralBasePatch s Z v).region} := by
  fin_cases s
  · exact oneNodeSewingPatch_isOpen_region _ _ v
  · exact secondInputSewingPatch_isOpen_region _ _ v

private theorem quadrilateralBasePatch_contDiffOn {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) :
    let C := quadrilateralBasePatch s Z v
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region := by
  fin_cases s
  · exact oneNodeSewingPatch_contDiffOn _ _ v
  · exact secondInputSewingPatch_contDiffOn _ _ v

/-- The endpoint patch has the complete local plumbing geometry, including
joint smoothness and the whole punctured component at the zero parameter. -/
theorem quadrilateralBoundarySewingPatch_geometry {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2)
    (d : Domain 2) :
    let C := quadrilateralBoundarySewingPatch s Z v d
    (∀ p, SewingPositive p → ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 1 0 × ℂ | w.2 ∈ (C.componentDomain w.1).surface} |
      w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : DiscAutomorphism, EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  let C := quadrilateralBoundarySewingPatch s Z v d
  let B := quadrilateralBasePatch s Z v
  let f := triangleNormalizer d
  let F (w : SewingParameters 1 0 × ℂ) := (w.1, f.toFun w.2)
  have hf := d.mapsTo_surface_of_punctures f (triangleNormalizer_puncture d)
  have hC : MapsTo Prod.snd C.region closedDisc := fun _ hw ↦ hw.1.1
  have hF : ContDiffOn ℝ ∞ F C.region :=
    contDiffOn_fst.prodMk (f.contDiffOn_closedDisc.comp contDiffOn_snd hC)
  have hJ : ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region :=
    (quadrilateralBasePatch_contDiffOn s Z v).comp hF (fun _ hw ↦ hw.2)
  refine ⟨?_, fun w hw ↦ ⟨hw.1, quadrilateralBasePatch_thin_subset s Z v hw.2⟩,
    fun p hp z hz ↦ ⟨hz, quadrilateralBasePatch_nodal_region s Z v p hp (hf hz)⟩, ?_,
    hJ, fun i ↦ (show ContDiff ℝ ∞ (fun _ : SewingParameters 1 0 ↦ d.angle i) from contDiff_const), fun p hp ↦
      ⟨quadrilateralBoundarySewingGauge s v d p hp, quadrilateralBoundarySewingPatch_eq_gauge s Z v d p hp⟩⟩
  · intro p hp
    let g := quadrilateralBoundarySewingGauge s v d p hp
    have hg := quadrilateralBoundarySewingPatch_eq_gauge s Z v d p hp
    refine ⟨hJ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ hz), ?_,
      fun z hz ↦ hz.1, ?_⟩
    · intro z hz w hw he
      exact g.inverse.1.injOn hz.1.1 hw.1.1 ((hg hz).symm.trans (he.trans (hg hw)))
    · intro z hz
      exact quadrilateralBasePatch_mapsTo s Z v p hp hz.2
  · let G (w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ d.surface}) :
        {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface} :=
      ⟨F w.val, hf w.property⟩
    have hG : Continuous G := by
      apply Continuous.subtype_mk
      have h := f.continuous.comp_continuous (continuous_snd.comp continuous_subtype_val)
        (fun w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ d.surface} ↦ w.property.1)
      exact (continuous_fst.comp continuous_subtype_val).prodMk h
    have he :
        {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ d.surface} | w.val ∈ C.region} =
        G ⁻¹' {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface} | w.val ∈ B.region} := by
      ext w
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
    change IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ d.surface} | w.val ∈ C.region}
    rw [he]
    exact (quadrilateralBasePatch_isOpen_region s Z v).preimage hG

/-- On any positive fibre, every quadrilateral patch has a disc automorphism
realizing its actual embedding on its actual region. -/
theorem quadrilateralPatch_embedding {O : Type} {q b m} {C : SewingPatch O q b 3 m}
    (hC : QuadrilateralPatch C) {p : SewingParameters q b} (hp : SewingPositive p) :
    (∀ z, (p, z) ∈ C.region → z ∈ closedDisc) ∧
      ∃ f : DiscAutomorphism, EqOn (C.embed p) f.toFun {z | (p, z) ∈ C.region} := by
  cases hC with
  | interior Z d =>
    have h := normalizedRepresentativeSewingPatch_geometry Z Z d ∅ (empty_subset _)
    exact ⟨fun _ hz ↦ ((h.1 p hp).2.2.1 hz).1, h.2.2.2.2.2.2 p hp⟩
  | boundary s Z v d =>
    exact ⟨fun _ hz ↦ hz.1.1,
      quadrilateralBoundarySewingGauge s v d p hp, quadrilateralBoundarySewingPatch_eq_gauge s Z v d p hp⟩

/-- The coordinate change of two actual component embeddings is the relative
disc gauge. The same formula works across different parameter dimensions. -/
theorem quadrilateralPatch_overlap_embedding {O : Type} {q b q' b' m m'}
    {C : SewingPatch O q b 3 m} {C' : SewingPatch O q' b' 3 m'}
    (hC : QuadrilateralPatch C) (hC' : QuadrilateralPatch C')
    {p : SewingParameters q b} {p' : SewingParameters q' b'} (hp : SewingPositive p) (hp' : SewingPositive p') :
    ∃ f : DiscAutomorphism, ∀ z, (p, z) ∈ C.region →
      (p', f.toFun z) ∈ C'.region → C.embed p z = C'.embed p' (f.toFun z) := by
  obtain ⟨hS, f, hf⟩ := quadrilateralPatch_embedding hC hp
  obtain ⟨_, g, hg⟩ := quadrilateralPatch_embedding hC' hp'
  refine ⟨f.trans g.symm, fun z hz hz' ↦ ?_⟩
  rw [hf hz, hg hz']
  change f.toFun z = g.toFun (g.invFun (f.toFun z))
  exact (g.inverse.2 (f.mapsTo_closed (hS z hz))).symm

end JainFirst.NativeInterface.V2
