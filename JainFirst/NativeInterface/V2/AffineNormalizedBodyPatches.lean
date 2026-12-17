module

public import JainFirst.NativeInterface.V2.AffineNormalizedRawPatches
public import JainFirst.NativeInterface.V2.AffineMarginBodyPatches
public import JainFirst.NativeInterface.V2.TreeMarkedParentTransport
import all JainFirst.NativeInterface.V2.AffineNormalizedRawPatches
import all JainFirst.NativeInterface.V2.AffineMarginBodyPatches
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineRawCutsPositive
import all JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Cards.ClassInvariantExtension
import all JainFirst.Floer.Polygon

/-!
The normalized version of the signed moving margin patches. On the
positive stratum each actual affine gauge is postcomposed by precisely
the marked stable parent normalizer.
-/

open Complex Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def normalizedSewingBodies (T : DomainTree O) (hT : T.Valid) (p : SewingParameters T.edges T.bodyCount)
    (v : Fin (T.edges + 1)) : Domain (T.arity v) := T.bodyDomains hT p.2 v

private theorem normalizedSewingBodies_contDiff (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun p ↦ (normalizedSewingBodies T hT p v).angle) :=
  (bodyDomains_angle_contDiff T hT v).comp contDiff_snd

/-- The actual marked normalization of the positive parent. -/
def affineNormalizedBodyParent (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) : NormalizedDomain T.sewnArity :=
  stableNormalizedDomain (T.sewnArity_stable hT) (T.affineBodyParentDomain hT p)

theorem affineNormalizedBodyParent_positive (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    T.affineNormalizedBodyParent hT p =
      stableNormalizedDomain (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp) := by
  rw [affineNormalizedBodyParent, affineBodyParentDomain_positive T hT p hp]

/-- The marked normalization postcomposed with the actual contraction gauge. -/
def affineNormalizedBodyGauge (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) : DiscAutomorphism :=
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let g := (U.affineContract hU p (fun e ↦ (hp e).le)).gauge v
  g.trans (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp))

/-- Signed moving component patches with the actual normalized parent. -/
def affineNormalizedBodySewingPatch (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v) :=
  let C := T.affineMarginBodySewingPatch hT v
  let R := T.rawNormalizedMarginRegion hT (normalizedSewingBodies T hT) Prod.fst v
  { C with
    parentDomain := fun p ↦ (T.affineNormalizedBodyParent hT p).val
    region := R
    thin := R ∩ C.thin
    embed := T.rawNormalizedMarginEmbed hT (normalizedSewingBodies T hT) Prod.fst v }

theorem affineNormalizedBodySewingPatch_representsVertex (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) : RepresentsVertex (T.affineNormalizedBodySewingPatch hT v) T v :=
  affineMarginBodySewingPatch_representsVertex T hT v

theorem affineNormalizedBodySewingPatch_nodal_region (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingNodal p) :
    {z | (p, z) ∈ (T.affineNormalizedBodySewingPatch hT v).region} =
      ((T.affineNormalizedBodySewingPatch hT v).componentDomain p).surface :=
  rawNormalizedMarginRegion_nodal T hT (normalizedSewingBodies T hT) Prod.fst v p hp

theorem affineNormalizedBodySewingPatch_region_open (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) :
    let C := T.affineNormalizedBodySewingPatch hT v
    IsOpen {w : {w : SewingParameters T.edges T.bodyCount × ℂ | w.2 ∈ (C.componentDomain w.1).surface} |
      w.val ∈ C.region} :=
  isOpen_rawNormalizedMarginRegion T hT (normalizedSewingBodies T hT) Prod.fst v
    (normalizedSewingBodies_contDiff T hT) (fun e ↦
      (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst)

theorem affineNormalizedBodySewingPatch_embed_contDiffOn (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) :
    let C := T.affineNormalizedBodySewingPatch hT v
    ContDiffOn ℝ ∞ (fun w : SewingParameters T.edges T.bodyCount × ℂ ↦ C.embed w.1 w.2) C.region :=
  contDiffOn_rawNormalizedMarginEmbed T hT (normalizedSewingBodies T hT) Prod.fst v
    (normalizedSewingBodies_contDiff T hT) (fun e ↦
      (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst)

theorem affineNormalizedBodySewingPatch_thin_subset_region (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) :
    (T.affineNormalizedBodySewingPatch hT v).thin ⊆ (T.affineNormalizedBodySewingPatch hT v).region :=
  inter_subset_left

theorem affineNormalizedBodySewingPatch_positive_region (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    {z | (p, z) ∈ (T.affineNormalizedBodySewingPatch hT v).region} =
      {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region} :=
  (rawNormalizedMarginRegion_positive T hT (normalizedSewingBodies T hT) v p hp).trans
    (affineMarginBodySewingPatch_positive_region T hT v p hp).symm

/-- The strict-margin neck pieces are literally the same positive source sets
after normalizing the parent. -/
theorem affineNormalizedBodySewingPatch_positive_thin (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    {z | (p, z) ∈ (T.affineNormalizedBodySewingPatch hT v).thin} =
      {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).thin} := by
  ext z
  constructor
  · exact fun hz ↦ hz.2
  · intro hz
    refine ⟨?_, hz⟩
    change z ∈ {w | (p, w) ∈ (T.affineNormalizedBodySewingPatch hT v).region}
    rw [affineNormalizedBodySewingPatch_positive_region T hT v p hp]
    exact affineMarginBodySewingPatch_thin_subset_region T hT v hz

private theorem outputHalfPlaneCoordinate_eq_of_heq {n m : ℕ} {d : Domain n} {e : Domain m}
    (h : n = m) (he : HEq d e) (w : ℂ) : outputHalfPlaneCoordinate d w = outputHalfPlaneCoordinate e w := by
  cases h
  rw [eq_of_heq he]

set_option maxHeartbeats 1500000 in
/-- The normalized positive embedding is exactly the ordered parent
normalizer after the actual affine contraction gauge. -/
theorem affineNormalizedBodySewingPatch_eq_actual (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineNormalizedBodySewingPatch hT v
    EqOn (C.embed p) (T.affineNormalizedBodyGauge hT v p hp).toFun {z | (p, z) ∈ C.region} := by
  let d := normalizedSewingBodies T hT
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let D := T.affineBodyPositiveDomain hT p hp
  let C := T.affineNormalizedBodySewingPatch hT v
  dsimp only
  intro z hz
  have hzReg : (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region := hz.1
  have hzS : z ∈ (d p v).surface := hz.1.1.1
  let y := (A.gauge v).toFun z
  have hV : A.contraction.vertex v = 0 := affinePositiveVertex_eq_zero U hU p hp _
  have hPt := (rawCutEval_positive_geometry T hT (d p) p hp v z hzS).2 hz.1.1.2.1
  change (T.rawDiscCutEval hT d affineSewingScales v p z).point =
    outputHalfPlaneCoordinate (A.contraction.tree.domain (A.contraction.vertex v)) y at hPt
  rw [hV] at hPt
  have hD : HEq (A.contraction.tree.domain 0) D :=
    (affineParentDomain_heq U hU p hp).trans (affineBodyPositiveDomain_heq T hT p hp)
  have hAr : A.contraction.tree.arity 0 = T.sewnArity :=
    (affineContract_positive_root_arity U hU p hp).trans (withComponentDomains_sewnArity T (d p))
  have hFr := outputHalfPlaneCoordinate_eq_of_heq hAr hD y
  have hY : y ∈ D.surface := by
    let P := T.affineMarginBodySewingPatch hT v
    have hE := affineMarginBodySewingPatch_eq_actual T hT v p hp hzReg
    have hS := (affineMarginBodySewingPatch_positive_geometry T hT v p hp).2.2.2 hzReg
    change P.embed p z ∈ (P.parentDomain p).surface at hS
    rw [affineMarginBodySewingPatch_parentDomain_positive T hT v p hp, hE] at hS
    exact hS
  obtain ⟨hFirst, hWidth⟩ := affineBodyPositiveDomain_anchors T hT p hp
  let h : 1 ≤ T.sewnArity := (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)
  change finiteCoordinate D ⟨0, h⟩ = U.firstFiniteCoordinate hU 0 at hFirst
  change inputWidth D h = U.assembledWidth hU p.1 0 at hWidth
  change cayley (T.rawNormalizedCoordinate hT d Prod.fst v p z) =
    (stableNormalizer (T.sewnArity_stable hT) D).toFun y
  rw [stableNormalizer_eq_normalizeUpperCoordinate (T.sewnArity_stable hT) D hY]
  change cayley (T.rawNormalizedCoordinate hT d Prod.fst v p z) =
    cayley (normalizeUpperCoordinate (finiteCoordinate D ⟨0, by have h := T.sewnArity_stable hT; omega⟩)
      (inputWidth D ((by decide : 1 ≤ 2).trans (T.sewnArity_stable hT))) (outputHalfPlaneCoordinate D y))
  unfold rawNormalizedCoordinate
  change cayley (normalizeUpperCoordinate (U.firstFiniteCoordinate hU 0) (U.assembledWidth hU p.1 0)
      (T.rawDiscCutEval hT d affineSewingScales v p z).point) = _
  rw [hPt, hFr, ← hFirst, ← hWidth]

/-- Exact postcomposition by the marked normalizer of the raw parent. -/
theorem affineNormalizedBodySewingPatch_eq_reframe (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineNormalizedBodySewingPatch hT v
    let B := T.affineMarginBodySewingPatch hT v
    let N := stableNormalizer (T.sewnArity_stable hT) (T.affineBodyParentDomain hT p)
    EqOn (C.embed p) (N.toFun ∘ B.embed p) {z | (p, z) ∈ C.region} := by
  dsimp only
  intro z hz
  rw [affineNormalizedBodySewingPatch_eq_actual T hT v p hp hz,
    affineBodyParentDomain_positive T hT p hp]
  change _ = (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)).toFun
    ((T.affineMarginBodySewingPatch hT v).embed p z)
  rw [affineMarginBodySewingPatch_eq_actual T hT v p hp hz.1]
  rfl

private theorem affineNormalizedBodyGauge_mapsTo_positive (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineNormalizedBodySewingPatch hT v
    MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface := by
  dsimp only
  intro z hz
  have hB := (affineMarginBodySewingPatch_positive_geometry T hT v p hp).2.2.2 hz.1
  have hS : (T.affineMarginBodySewingPatch hT v).embed p z ∈ (T.affineBodyParentDomain hT p).surface := hB
  rw [affineNormalizedBodySewingPatch_eq_reframe T hT v p hp hz]
  let d := T.affineBodyParentDomain hT p
  let h := T.sewnArity_stable hT
  exact d.mapsTo_surface_of_punctures (stableNormalizer h d) (stableNormalizer_puncture h d) hS

theorem affineNormalizedBodySewingPatch_positive_geometry (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineNormalizedBodySewingPatch hT v
    let R := {z | (p, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) R ∧ InjOn (C.embed p) R ∧ R ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) R (C.parentDomain p).surface := by
  let C := T.affineNormalizedBodySewingPatch hT v
  let f := T.affineNormalizedBodyGauge hT v p hp
  let R := {z | (p, z) ∈ C.region}
  have hEq : EqOn (C.embed p) f.toFun R := affineNormalizedBodySewingPatch_eq_actual T hT v p hp
  have hS : R ⊆ (C.componentDomain p).surface := fun _ hz ↦ hz.1.1.1
  have hClosed : R ⊆ closedDisc := fun _ hz ↦ (hS hz).1
  refine ⟨(f.contDiffOn_closedDisc.mono hClosed).congr hEq, ?_, hS,
    affineNormalizedBodyGauge_mapsTo_positive T hT v p hp⟩
  intro x hx y hy hxy
  apply f.inverse.1.injOn (hClosed hx) (hClosed hy)
  rwa [← hEq hx, ← hEq hy]

/-- Full positive surface coverage survives exactly the same marked
parent normalization. -/
theorem affineNormalizedBodySewingPatch_positive_cover (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (⋃ v, (T.affineNormalizedBodySewingPatch hT v).embed p ''
      {z | (p, z) ∈ (T.affineNormalizedBodySewingPatch hT v).region}) =
      ((T.affineNormalizedBodySewingPatch hT 0).parentDomain p).surface := by
  let E := T.affineBodyParentDomain hT p
  let h := T.sewnArity_stable hT
  let N := stableNormalizer h E
  let D := (T.affineNormalizedBodyParent hT p).val
  let image (v : Fin (T.edges + 1)) := (T.affineMarginBodySewingPatch hT v).embed p ''
    {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region}
  have hIm (v : Fin (T.edges + 1)) :
      (T.affineNormalizedBodySewingPatch hT v).embed p ''
        {z | (p, z) ∈ (T.affineNormalizedBodySewingPatch hT v).region} = N.toFun '' image v := by
    have hEq := affineNormalizedBodySewingPatch_eq_reframe T hT v p hp
    dsimp only at hEq
    change _ = N.toFun '' ((T.affineMarginBodySewingPatch hT v).embed p ''
      {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region})
    rw [image_image, ← affineNormalizedBodySewingPatch_positive_region T hT v p hp]
    exact hEq.image_eq
  simp only [hIm, ← image_iUnion]
  have hCover : (⋃ v, image v) = E.surface := affineMarginBodySewingPatch_positive_cover T hT p hp
  rw [hCover]
  change N.toFun '' E.surface = D.surface
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact E.mapsTo_surface_of_punctures N (stableNormalizer_puncture h E) hy
  · intro hz
    have hy : N.invFun z ∈ E.surface :=
      D.mapsTo_surface_of_punctures N.symm (stableNormalizer_inv_puncture h E) hz
    exact ⟨N.invFun z, hy, N.inverse.2 hz.1⟩

end JainFirst.NativeInterface.V2.DomainTree

namespace JainFirst.NativeInterface.V2

/-- The actual normalized signed moving atlas, indexed by the stable shapes. -/
def affineNormalizedBodyAtlas (O : Type) (q b n m : ℕ) : Set (SewingPatch O q b n m) :=
  {C | ∃ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)),
    q = T.edges ∧ b = T.bodyCount ∧ n = T.sewnArity ∧ m = T.arity v ∧ HEq C (T.affineNormalizedBodySewingPatch hT v)}

private theorem affineNormalizedBodyAtlas_forall {O : Type} (P : ∀ q b n m, SewingPatch O q b n m → Prop)
    (h : ∀ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) (T.affineNormalizedBodySewingPatch hT v)) :
    ∀ q b n m C, C ∈ affineNormalizedBodyAtlas O q b n m → P q b n m C := by
  intro q b n m C hC
  obtain ⟨T, hT, v, rfl, rfl, rfl, rfl, heq⟩ := hC
  rw [eq_of_heq heq]
  exact h T hT v

/-- On every stable tree the normalized patches give the local geometric
plumbing realization with the actual strictly inset collars. -/
theorem affineNormalizedBodyAtlas_realization (O : Type) : PlumbingRealization (affineNormalizedBodyAtlas O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT v
    refine ⟨T.bodyCount, T.sewnArity, T.affineNormalizedBodySewingPatch hT v,
      ⟨T, hT, v, rfl, rfl, rfl, rfl, HEq.rfl⟩, rfl, ?_⟩
    exact T.affineNormalizedBodySewingPatch_representsVertex hT v
  · exact affineNormalizedBodyAtlas_forall _ (fun T hT v ↦ T.affineNormalizedBodySewingPatch_positive_geometry hT v)
  · exact affineNormalizedBodyAtlas_forall _ (fun T hT v ↦ T.affineNormalizedBodySewingPatch_thin_subset_region hT v)
  · apply affineNormalizedBodyAtlas_forall
    intro T hT v
    refine ⟨?_, T.affineNormalizedBodySewingPatch_region_open hT v, T.affineNormalizedBodySewingPatch_embed_contDiffOn hT v,
      T.affineMarginBodySewingPatch_component_angles hT v, ?_⟩
    · intro p hp z hz
      change z ∈ {w | (p, w) ∈ (T.affineNormalizedBodySewingPatch hT v).region}
      rwa [T.affineNormalizedBodySewingPatch_nodal_region hT v p hp]
    · intro p hp
      exact ⟨_, T.affineNormalizedBodySewingPatch_eq_actual hT v p hp⟩

end JainFirst.NativeInterface.V2
