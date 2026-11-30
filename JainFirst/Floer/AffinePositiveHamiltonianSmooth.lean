module

public import JainFirst.Floer.AffinePositivePathInverse
public import JainFirst.NativeInterface.V2.AffineTreePatches
public import JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Joint smoothness of affine parent covectors from their exact cut restrictions. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

set_option backward.isDefEq.respectTransparency false

/-- The total positive family of actual punctured parents. -/
def affinePositiveSurface (b : ℕ) : Set (SewingParameters T.edges b × ℂ) :=
  {q | ∃ hp : SewingPositive q.1, q.2 ∈ (T.affineParentDomain hT q.1 hp).surface}

/-- The positive cut in the total original component coordinates. -/
def affinePositiveSourceCut (b : ℕ) (v : Fin (T.edges + 1)) : Set (SewingParameters T.edges b × ℂ) :=
  {q | SewingPositive q.1 ∧ q ∈ (T.affineSewingPatch hT b v).region}

/-- The image of a positive cut in the total sewn family. -/
def affinePositiveImageCut (b : ℕ) (v : Fin (T.edges + 1)) : Set (SewingParameters T.edges b × ℂ) :=
  {q | SewingPositive q.1 ∧ q.2 ∈ T.affineSewingPatchImage hT v q.1}

theorem affinePositiveImageCut_subset_surface (v : Fin (T.edges + 1)) :
    T.affinePositiveImageCut hT b v ⊆ T.affinePositiveSurface hT b := by
  rintro ⟨p,y⟩ ⟨hp, hy⟩
  obtain ⟨z, hz, he⟩ := hy
  change (T.affineSewingPatch hT b v).embed p z = y at he
  refine ⟨hp, ?_⟩
  change y ∈ (T.affineParentDomain hT p hp).surface
  rw [← he, ← T.affineSewingPatch_parentDomain_positive hT v p hp]
  exact (T.affineSewingPatch_positive_geometry hT v p hp).2.2.2 hz

theorem affinePositiveImageCut_cover :
    (⋃ v, T.affinePositiveImageCut hT b v) = T.affinePositiveSurface hT b := by
  apply subset_antisymm (iUnion_subset (T.affinePositiveImageCut_subset_surface hT))
  rintro ⟨p,y⟩ ⟨hp, hy⟩
  rw [← T.affineSewingPatch_parentDomain_positive hT 0 p hp, ← T.affineSewingPatch_positive_cover hT p hp] at hy
  obtain ⟨v, hv⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨v, hp, hv⟩

private theorem affinePathInverse_mem_sourceCut_iff (v : Fin (T.edges + 1))
    {q : SewingParameters T.edges b × ℂ} (hq : q ∈ T.affinePositiveSurface hT b) :
    (q.1, T.affinePathInverse hT v q) ∈ T.affinePositiveSourceCut hT b v ↔
      q ∈ T.affinePositiveImageCut hT b v := by
  obtain ⟨hp, hy⟩ := hq
  let g := (T.affineContract hT q.1 (fun e ↦ (hp e).le)).gauge v
  have he := T.affinePathInverse_eq_actual hT q.1 hp v hy
  unfold affinePositiveSourceCut affinePositiveImageCut affineSewingPatchImage
  change (SewingPositive q.1 ∧ (q.1, T.affinePathInverse hT v q) ∈ (T.affineSewingPatch hT b v).region) ↔
    (SewingPositive q.1 ∧ q.2 ∈ (T.affineSewingPatch hT b v).embed q.1 ''
      {z | (q.1, z) ∈ (T.affineSewingPatch hT b v).region})
  rw [he, T.affineSewingPatch_embed_eq hT v q.1 (fun e ↦ (hp e).le)]
  change (SewingPositive q.1 ∧ (q.1, g.invFun q.2) ∈ (T.affineSewingPatch hT b v).region) ↔
    (SewingPositive q.1 ∧ q.2 ∈ g.toFun '' {z | (q.1, z) ∈ (T.affineSewingPatch hT b v).region})
  refine and_congr_right fun _ ↦ ⟨fun hz ↦ ⟨_, hz, g.inverse.2 hy.1⟩, ?_⟩
  rintro ⟨z, hz, hzy⟩
  rw [← hzy, g.inverse.1 (T.affineSewingPatch_region_subset_surface hT v q.1 hz).1]
  exact hz

/-- Joint relative openness of a source cut passes to its actual image,
including the two boundary arcs of the closed disc. -/
theorem affinePositiveImageCut_open (v : Fin (T.edges + 1))
    (hopen : IsOpen {q : {q : SewingParameters T.edges b × ℂ | q.2 ∈ (T.domain v).surface} |
      q.val ∈ T.affinePositiveSourceCut hT b v}) :
    IsOpen {q : T.affinePositiveSurface hT b | q.val ∈ T.affinePositiveImageCut hT b v} := by
  let P := SewingParameters T.edges b
  let S := T.affinePositiveSurface hT b
  let U := {q : P × ℂ | q.2 ∈ (T.domain v).surface}
  let F (q : P × ℂ) := (q.1, T.affinePathInverse hT v q)
  have hF : ContinuousOn F S := by
    apply continuousOn_fst.prodMk
    intro q hq
    obtain ⟨hp, hq⟩ := hq
    exact (T.affinePathInverse_contDiffAt hT q.1 hp v hq).continuousAt.continuousWithinAt
  have hfClosed {q : P × ℂ} (hq : q ∈ S) : (F q).2 ∈ closedDisc := by
    obtain ⟨hp, hq⟩ := hq
    change T.affinePathInverse hT v q ∈ closedDisc
    rw [T.affinePathInverse_eq_actual hT q.1 hp v hq]
    exact ((T.affineContract hT q.1 (fun e ↦ (hp e).le)).gauge v).mapsTo_closed_inv hq.1
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp hopen
  let H (q : S) : P × ℂ := F q.val
  have hH : Continuous H := continuousOn_iff_continuous_domRestrict.mp hF
  have hEq : {q : S | q.val ∈ T.affinePositiveImageCut hT b v} =
      H ⁻¹' ((Prod.snd ⁻¹' (range (T.domain v).puncture)ᶜ) ∩ W) := by
    ext q
    change q.val ∈ T.affinePositiveImageCut hT b v ↔
      (F q.val).2 ∈ (range (T.domain v).puncture)ᶜ ∧ F q.val ∈ W
    rw [← T.affinePathInverse_mem_sourceCut_iff hT v q.property]
    constructor
    · intro hq
      have hD : F q.val ∈ U := T.affineSewingPatch_region_subset_surface hT v q.val.1 hq.2
      exact ⟨hD.2, (Set.ext_iff.mp he ⟨F q.val,hD⟩).mpr hq⟩
    · intro hq
      have hD : F q.val ∈ U := ⟨hfClosed q.property, hq.1⟩
      exact (Set.ext_iff.mp he ⟨F q.val,hD⟩).mp hq.2
  rw [hEq]
  exact (((T.domain v).isOpen_compl_punctures.preimage continuous_snd).inter hW).preimage hH

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

omit [IsManifold I ∞ M] in
private theorem source_contMDiffOn_of_open_cover {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type} {S : Set A} {U : ι → Set A}
    (hsub : ∀ i, U i ⊆ S) (hopen : ∀ i, IsOpen {q : S | q.val ∈ U i})
    (hcover : S ⊆ ⋃ i, U i) {f : A × M → ℝ}
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ, A).prod I) 𝓘(ℝ) ∞ f (U i ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, A).prod I) 𝓘(ℝ) ∞ f (S ×ˢ univ) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp.1)
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp (hopen i)
  have he' (z : S) : z.val ∈ V ↔ z.val ∈ U i := Set.ext_iff.mp he z
  have hset : U i ×ˢ (univ : Set M) = (S ×ˢ univ) ∩ (V ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨⟨hsub i hw.1, hw.2⟩, ⟨(he' ⟨w.1, hsub i hw.1⟩).mpr hw.1, hw.2⟩⟩
    · rintro ⟨hS,hW⟩
      exact ⟨(he' ⟨w.1,hS.1⟩).mp hW.1, hW.2⟩
  have hpV : p ∈ V ×ˢ (univ : Set M) := ⟨(he' ⟨p.1,hp.1⟩).mpr hi, hp.2⟩
  apply (hf i p ⟨hi,hp.2⟩).mono_of_mem_nhdsWithin
  rw [hset]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hV.prod isOpen_univ).mem_nhds hpV))

private theorem affineInverse_mapsTo_component (v : Fin (T.edges + 1)) :
    MapsTo (T.affinePathInverse hT v) (T.affinePositiveImageCut hT b v) (T.domain v).surface := by
  intro q hq
  have hS := T.affinePositiveImageCut_subset_surface hT v hq
  have hm := (T.affinePathInverse_mem_sourceCut_iff hT v hS).mpr hq
  exact T.affineSewingPatch_region_subset_surface hT v q.1 hm.2

private theorem affinePositiveLocalHamiltonian_smooth (v : Fin (T.edges + 1))
    (D : PolygonData (T.domain v) form) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (SewingParameters T.edges b × ℂ) × M ↦
        D.hamiltonianForm (T.affinePathInverse hT v q.1) q.2
          (fderiv ℝ (fun z ↦ T.affinePathInverse hT v (q.1.1,z)) q.1.2 w))
      (T.affinePositiveImageCut hT b v ×ˢ univ) := by
  let P := SewingParameters T.edges b
  let F (q : (P × ℂ) × M) : P × ℂ × M := (q.1.1,q.1.2,q.2)
  have hF : ContMDiff (𝓘(ℝ, P × ℂ).prod I) ((𝓘(ℝ,P)).prod ((𝓘(ℝ,ℂ)).prod I)) ∞ F := by
    have hp : ContMDiff (𝓘(ℝ, P × ℂ).prod I) 𝓘(ℝ,P) ∞
        (fun q : (P × ℂ) × M ↦ q.1.1) :=
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P × ℂ → P)).contMDiff.comp contMDiff_fst
    have hz : ContMDiff (𝓘(ℝ, P × ℂ).prod I) 𝓘(ℝ,ℂ) ∞
        (fun q : (P × ℂ) × M ↦ q.1.2) :=
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × ℂ → ℂ)).contMDiff.comp contMDiff_fst
    exact hp.prodMk (hz.prodMk contMDiff_snd)
  have hg (q : P × ℂ) (hq : q ∈ T.affinePositiveImageCut hT b v) :
      ContDiffAt ℝ ∞ (T.affinePathInverse hT v) q := by
    obtain ⟨hp, hS⟩ := T.affinePositiveImageCut_subset_surface hT v hq
    exact T.affinePathInverse_contDiffAt hT q.1 hp v hS
  exact (polygonHamiltonian_pullbackFamily_smooth D hg (T.affineInverse_mapsTo_component hT v) w).comp
    hF.contMDiffOn (fun _ hq ↦ hq.1)

/-- A family with exact cut pullbacks is jointly smooth on the entire
positive sewn parent family. -/
theorem affinePositiveHamiltonianForm_family_smooth
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
    (K : SewingParameters T.edges b → ℂ → M → ℂ →L[ℝ] ℝ)
    (hopen : ∀ v : Fin (T.edges + 1),
      IsOpen {q : {q : SewingParameters T.edges b × ℂ | q.2 ∈ (T.domain v).surface} |
        q.val ∈ T.affinePositiveSourceCut hT b v})
    (hK : ∀ (p : SewingParameters T.edges b), SewingPositive p → ∀ (v : Fin (T.edges + 1)) (z : ℂ),
      let C := T.affineSewingPatch hT b v
      (p,z) ∈ C.region → ∀ x w,
        K p (C.embed p z) x (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z w) =
          (D v).hamiltonianForm z x w) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (SewingParameters T.edges b × ℂ) × M ↦ K q.1.1 q.1.2 q.2 w)
      (T.affinePositiveSurface hT b ×ˢ univ) := by
  apply source_contMDiffOn_of_open_cover (T.affinePositiveImageCut_subset_surface hT)
    (fun v ↦ T.affinePositiveImageCut_open hT v (hopen v)) (T.affinePositiveImageCut_cover hT).ge
  intro v
  apply (T.affinePositiveLocalHamiltonian_smooth hT v (D v) w).congr
  rintro ⟨⟨p,y⟩,x⟩ hq
  have hI := hq.1
  obtain ⟨hp, hY⟩ := T.affinePositiveImageCut_subset_surface hT v hI
  let C := T.affineSewingPatch hT b v
  let g := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v
  let z := g.invFun y
  have hz : (p,z) ∈ C.region := by
    have h := (T.affinePathInverse_mem_sourceCut_iff hT v (show (p,y) ∈ T.affinePositiveSurface hT b
      from ⟨hp,hY⟩)).mpr hI
    have h' := h.2
    rw [T.affinePathInverse_eq_actual hT p hp v hY] at h'
    exact h'
  have hZ := T.affineSewingPatch_region_subset_surface hT v p hz
  have hEmb : C.embed p = g.toFun := T.affineSewingPatch_embed_eq hT v p (fun e ↦ (hp e).le)
  have hD : fderivWithin ℝ g.toFun (T.domain v).surface z = fderivWithin ℝ g.toFun closedDisc z :=
    ((g.differentiableWithinAt_closedDisc hZ.1).hasFDerivWithinAt.mono
      (show (T.domain v).surface ⊆ closedDisc from fun _ hz' ↦ hz'.1)).fderivWithin
        ((T.domain v).uniqueDiffOn_surface z hZ)
  have hEval := hK p hp v z hz x (fderivWithin ℝ g.invFun closedDisc y w)
  change K p (C.embed p z) x
    (fderivWithin ℝ (C.embed p) (T.domain v).surface z (fderivWithin ℝ g.invFun closedDisc y w)) = _ at hEval
  rw [hEmb, hD] at hEval
  have hDInv : fderivWithin ℝ g.toFun closedDisc z (fderivWithin ℝ g.invFun closedDisc y w) = w :=
    inverse_differential g.symm hY.1 w
  rw [hDInv, show g.toFun z = y from g.inverse.2 hY.1] at hEval
  rw [T.affinePathInverse_eq_actual hT p hp v hY, ← T.affinePathInverse_fderivWithin_actual hT p hp v hY]
  exact hEval

end JainFirst.NativeInterface.V2.DomainTree
