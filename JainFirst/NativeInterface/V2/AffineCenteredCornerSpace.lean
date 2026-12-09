module

public import JainFirst.NativeInterface.V2.AffineSewingCornerGraph
import all JainFirst.NativeInterface.V2.AffineSewingCornerGraph
import all JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap
import all JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Maps.OpenQuotient

/-! The topology obtained by gluing the actual harmonic centered corners
at a fixed ordered parent label list. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n : ℕ}

/-- A harmonic centered chart for a fixed sewn arity and parent label list. -/
structure AffineCenteredChart (X : Fin (n+1) → O) where
  tree : DomainTree O
  valid : tree.Valid
  vertex : Fin (tree.edges+1)
  arity_eq : tree.sewnArity = n
  labels_eq : HEq (tree.affineNormalizedCenteredSewingPatch valid vertex).parentLabels X

namespace AffineCenteredChart

variable {X : Fin (n+1) → O}

abbrev ParameterCone (A : AffineCenteredChart X) :=
  {p : SewingParameters A.tree.edges A.tree.bodyCount // ∀ e, 0 ≤ p.1 e}

abbrev patch (A : AffineCenteredChart X) :=
  A.tree.affineNormalizedCenteredSewingPatch A.valid A.vertex

private theorem patch_mem_atlas (A : AffineCenteredChart X) :
    A.patch ∈ affineNormalizedCenteredAtlas O A.tree.edges A.tree.bodyCount A.tree.sewnArity (A.tree.arity A.vertex) := by
  exact ⟨A.tree,A.valid,A.vertex,rfl,rfl,rfl,rfl,HEq.rfl⟩

private theorem sharedLimit_of_reparamOverlap (C : AffineChartPair O)
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter)
    (h : p ∈ C.reparamOverlap ((affineCenteredCornerFamily O).reparam C.source C.source_valid)
      ((affineCenteredCornerFamily O).reparam C.target C.target_valid)) :
    let F := (affineCenteredCornerFamily O).reparam C.source C.source_valid
    let G := (affineCenteredCornerFamily O).reparam C.target C.target_valid
    SewingSharedParentLimit (C.source.affineNormalizedCenteredSewingPatch C.source_valid v)
      (C.target.affineNormalizedCenteredSewingPatch C.target_valid w) p (C.reparamTransition F G p) := by
  let P := affineCenteredCornerFamily O
  let F := P.reparam C.source C.source_valid
  let G := P.reparam C.target C.target_valid
  obtain ⟨ps,qs,hS,hP,hQ⟩ := C.reparamOverlap_approached_by_positive_pairs F G p h
  refine ⟨ps,qs,fun k ↦ ⟨(hS k).1,(hS k).2.1,?_⟩,hP,hQ⟩
  exact (heq_of_eq (P.parent_eq C.source C.source_valid v (ps k) (hS k).1)).trans
    ((heq_of_cast C.arity_eq (hS k).2.2).trans
      (heq_of_eq (P.parent_eq C.target C.target_valid w (qs k) (hS k).2.1)).symm)

set_option maxHeartbeats 1800000 in
/-- The points that match an open part of another chart form a relatively
open set in the closed source cone. -/
theorem isOpen_matching (A B : AffineCenteredChart X) (W : Set B.ParameterCone) (hW : IsOpen W) :
    IsOpen {p : A.ParameterCone | ∃ q ∈ W, SewingSharedParentLimit A.patch B.patch p.val q.val} := by
  let C : AffineChartPair O := ⟨A.tree,B.tree,A.valid,B.valid,A.arity_eq.trans B.arity_eq.symm⟩
  let P := affineCenteredCornerFamily O
  let F := P.reparam A.tree A.valid
  let G := P.reparam B.tree B.valid
  let U : Set A.ParameterCone := {p | p.val ∈ C.reparamOverlap F G}
  have hU : IsOpen U := C.reparamOverlap_relOpen F G
  let incl (p : U) : C.reparamOverlap F G := ⟨p.val.val,p.property⟩
  have hval : Continuous (fun p : U ↦ p.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous incl := hval.subtype_mk (fun p : U ↦ p.property)
  let f (p : U) : B.ParameterCone := ⟨C.reparamTransition F G p.val.val,
    C.symm.reparamOverlap_nonnegative G F ((C.reparamTransition_maps_and_inverse F G p.val.val p.property).1)⟩
  have hf : Continuous f := by
    have h := continuousOn_iff_continuous_domRestrict.mp (C.contDiffOn_reparamTransition F G).continuousOn
    exact (h.comp hc).subtype_mk _
  let V : Set A.ParameterCone := Subtype.val '' (f ⁻¹' W)
  have hV : IsOpen V := hU.isOpenMap_subtype_val _ (hf.isOpen_preimage _ hW)
  have hEq : {p : A.ParameterCone | ∃ q ∈ W, SewingSharedParentLimit A.patch B.patch p.val q.val} = V := by
    ext p
    constructor
    · rintro ⟨q,hq,hpq⟩
      obtain ⟨hp,he⟩ := P.sharedParentLimit_overlap C A.vertex B.vertex p.val q.val hpq
      refine ⟨⟨p,hp⟩,?_,rfl⟩
      change f ⟨p,hp⟩ ∈ W
      have hF : f ⟨p,hp⟩ = q := Subtype.ext he
      rwa [hF]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,hx,sharedLimit_of_reparamOverlap C A.vertex B.vertex x.val.val x.property⟩
  rwa [hEq]

end AffineCenteredChart

abbrev AffineCenteredChartPoint (X : Fin (n+1) → O) :=
  Σ A : AffineCenteredChart X, A.ParameterCone

/-- The equivalence relation on the genuine harmonic chart cones. -/
def affineCenteredCornerSetoid (X : Fin (n+1) → O) : Setoid (AffineCenteredChartPoint X) where
  r x y := SewingSharedParentLimit x.1.patch y.1.patch x.2.val y.2.val
  iseqv := ⟨fun x ↦ SewingSharedParentLimit.refl x.1.patch x.2.val x.2.property,
    fun h ↦ h.symm, fun {x y z} hxy hyz ↦
      affineNormalizedCentered_sharedParentLimit_trans x.1.tree y.1.tree z.1.tree
        x.1.valid y.1.valid z.1.valid x.1.vertex y.1.vertex z.1.vertex
        (x.1.arity_eq.trans y.1.arity_eq.symm) (y.1.arity_eq.trans z.1.arity_eq.symm)
        x.2.val y.2.val z.2.val hxy hyz⟩

abbrev AffineCenteredCornerSpace (X : Fin (n+1) → O) :=
  Quotient (affineCenteredCornerSetoid X)

abbrev affineCenteredCornerProj (X : Fin (n+1) → O) :
    AffineCenteredChartPoint X → AffineCenteredCornerSpace X :=
  Quotient.mk (affineCenteredCornerSetoid X)

theorem affineCenteredCornerProj_eq_iff (X : Fin (n+1) → O)
    (x y : AffineCenteredChartPoint X) :
    affineCenteredCornerProj X x = affineCenteredCornerProj X y ↔
      SewingSharedParentLimit x.1.patch y.1.patch x.2.val y.2.val :=
  ⟨Quotient.exact,fun h ↦ @Quotient.sound _ (affineCenteredCornerSetoid X) x y h⟩

/-- The quotient projects open subsets of the disjoint union to open
subsets of the actual corner space. -/
theorem affineCenteredCornerProj_isOpenMap (X : Fin (n+1) → O) :
    IsOpenMap (affineCenteredCornerProj X) := by
  intro W hW
  let f := affineCenteredCornerProj X
  have hf : IsQuotientMap f := isQuotientMap_quotient_mk'
  apply hf.isOpen_preimage.mp
  rw [isOpen_sigma_iff]
  intro A
  have hEq : (Sigma.mk A) ⁻¹' (f ⁻¹' (f '' W)) =
      ⋃ B : AffineCenteredChart X, {p : A.ParameterCone |
        ∃ q : B.ParameterCone, Sigma.mk B q ∈ W ∧ SewingSharedParentLimit A.patch B.patch p.val q.val} := by
    ext p
    constructor
    · rintro ⟨⟨B,q⟩,hq,he⟩
      exact mem_iUnion.mpr ⟨B,q,hq,(affineCenteredCornerProj_eq_iff X _ _).mp he.symm⟩
    · intro hp
      obtain ⟨B,q,hq,hPQ⟩ := mem_iUnion.mp hp
      exact ⟨⟨B,q⟩,hq,(affineCenteredCornerProj_eq_iff X _ _).mpr hPQ.symm⟩
  rw [hEq]
  exact isOpen_iUnion fun B ↦ A.isOpen_matching B _ (continuous_sigmaMk.isOpen_preimage _ hW)

private theorem isClosed_cornerSetoid (X : Fin (n+1) → O) :
    IsClosed {p : AffineCenteredChartPoint X × AffineCenteredChartPoint X |
      SewingSharedParentLimit p.1.1.patch p.2.1.patch p.1.2.val p.2.2.val} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨A,p⟩,⟨B,q⟩⟩ h
  let S : Set (A.ParameterCone × B.ParameterCone) :=
    {u | SewingSharedParentLimit A.patch B.patch u.1.val u.2.val}
  have hS : IsClosed S := (SewingSharedParentLimit.isClosed A.patch B.patch).preimage
    (continuous_subtype_val.prodMap continuous_subtype_val)
  have hN : (p,q) ∈ Sᶜ := h
  obtain ⟨U,V,hU,hp,hV,hq,hs⟩ := mem_nhds_prod_iff'.1 (hS.isOpen_compl.mem_nhds hN)
  have hU' : IsOpen (Sigma.mk A '' U : Set (AffineCenteredChartPoint X)) := isOpenMap_sigmaMk _ hU
  have hV' : IsOpen (Sigma.mk B '' V : Set (AffineCenteredChartPoint X)) := isOpenMap_sigmaMk _ hV
  apply Filter.mem_of_superset ((hU'.prod hV').mem_nhds ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩)
  rintro ⟨x,y⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  exact @hs (a,b) ⟨ha,hb⟩

/-- Closed chart relations and the open quotient map give a Hausdorff
space of marked harmonic corners. -/
theorem affineCenteredCornerSpace_t2 (X : Fin (n+1) → O) : T2Space (AffineCenteredCornerSpace X) := by
  rw [t2_iff_isClosed_diagonal]
  let f := affineCenteredCornerProj X
  have hf : IsQuotientMap f := isQuotientMap_quotient_mk'
  have hO : IsOpenMap f := affineCenteredCornerProj_isOpenMap X
  have hP : IsQuotientMap (Prod.map f f) := (hO.prodMap hO).isQuotientMap
    (hf.continuous.prodMap hf.continuous) (hf.surjective.prodMap hf.surjective)
  rw [← hP.isClosed_preimage]
  have hEq : (Prod.map f f) ⁻¹' diagonal (AffineCenteredCornerSpace X) =
      {p : AffineCenteredChartPoint X × AffineCenteredChartPoint X |
        SewingSharedParentLimit p.1.1.patch p.2.1.patch p.1.2.val p.2.2.val} := by
    ext p
    exact affineCenteredCornerProj_eq_iff X p.1 p.2
  rw [hEq]
  exact isClosed_cornerSetoid X

namespace AffineCenteredChart

variable {X : Fin (n+1) → O} (A : AffineCenteredChart X)

abbrev intoCornerSpace (p : A.ParameterCone) : AffineCenteredCornerSpace X :=
  affineCenteredCornerProj X ⟨A,p⟩

/-- Each actual corner cone embeds as its open coordinate neighborhood
in the quotient. -/
theorem intoCornerSpace_isOpenEmbedding : IsOpenEmbedding A.intoCornerSpace := by
  have hQ : IsQuotientMap (affineCenteredCornerProj X) := isQuotientMap_quotient_mk'
  refine .of_continuous_injective_isOpenMap (hQ.continuous.comp continuous_sigmaMk) ?_
    ((affineCenteredCornerProj_isOpenMap X).comp isOpenMap_sigmaMk)
  intro p q h
  have hr := (affineCenteredCornerProj_eq_iff X ⟨A,p⟩ ⟨A,q⟩).mp h
  exact Subtype.ext (affineNormalizedCenteredAtlas_sharedParentLimit_target_unique A.patch A.patch
    A.patch_mem_atlas A.patch_mem_atlas rfl p.val p.val q.val
    (SewingSharedParentLimit.refl A.patch p.val p.property) hr)

end AffineCenteredChart

end JainFirst.NativeInterface.V2
