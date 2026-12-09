module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
public import JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
public import JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! Prepare one normalized atlas on the same compressed coordinates,
centered cut regions, and ordered gauges as the simultaneous gluing. -/

open Filter Function Set Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {O : Type} (T : DomainTree O) (hT : T.Valid) (R : T.AffineBodyRadii hT)

/-- The chosen finite and output radii on each installed body vary smoothly. -/
structure AffineBodyRadiiRegular : Prop where
  input : ∀ (v : Fin (T.edges+1)) (i : Fin (T.arity v)), ContDiff ℝ ∞ (fun u : Fin T.bodyCount → ℝ ↦ (R u v).input i)
  output : ∀ (v : Fin (T.edges+1)), ContDiff ℝ ∞ (fun u : Fin T.bodyCount → ℝ ↦ (R u v).output)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "compress" => T.affineBodyCompressedParametersWith hT R
local notation "bodies" => (T.bodyDomains hT ∘ Prod.snd)

def affineNormalizedCenteredRegionWith (v : Fin (T.edges+1)) : Set (Param × ℂ) :=
  (fun w : Param × ℂ ↦ (compress w.1,w.2)) ⁻¹' T.normalizedCenteredPhysicalRegion hT R v

def affineNormalizedCenteredEmbedWith (v : Fin (T.edges+1)) (p : Param) (z : ℂ) : ℂ :=
  T.rawNormalizedPathEmbed hT bodies Prod.fst v (compress p) z

/-- The actual prepared centered normalized patch, in the signed parameters
before the smooth compression. -/
@[expose] def affineNormalizedCenteredSewingPatchWith (v : Fin (T.edges+1)) :
    SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v) :=
  let region := T.affineNormalizedCenteredRegionWith hT R
  let G := T.affineNormalizedCenteredEmbedWith hT R
  { parentLabels := T.affineParentLabels hT T.bodyCount
    componentLabels := T.labels v
    componentDomain := fun p ↦ T.bodyDomains hT p.2 v
    parentDomain := fun p ↦ (T.affineNormalizedBodyParent hT (compress p)).val
    region := region v
    thin := region v ∩ {w | SewingPositive w.1 ∧ ∃ a, a ≠ v ∧
      G v w.1 w.2 ∈ G a w.1 '' {z | (w.1,z) ∈ region a}}
    embed := G v }

theorem affineNormalizedCenteredSewingPatchWith_parent (v : Fin (T.edges+1)) (p : Param) :
    (T.affineNormalizedCenteredSewingPatchWith hT R v).parentDomain p =
      (T.affineNormalizedBodyParent hT (compress p)).val := rfl

theorem affineNormalizedCenteredSewingPatchWith_component (v : Fin (T.edges+1)) (p : Param) :
    (T.affineNormalizedCenteredSewingPatchWith hT R v).componentDomain p = T.bodyDomains hT p.2 v := rfl

private theorem affineNormalizedCenteredSewingPatchWith_subset_source (v : Fin (T.edges+1))
    {p : Param} {z : ℂ} (hz : (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region) :
    z ∈ (T.bodyDomains hT p.2 v).surface := by
  have hC : (compress p,z) ∈ T.normalizedCenteredPhysicalRegion hT R v := hz
  obtain ⟨hz, _⟩ := hC.1
  simpa only [affineBodyCompressedParametersWith_body] using hz

theorem affineNormalizedCenteredSewingPatchWith_nodal_region (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingNodal p) :
    {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region} = (T.bodyDomains hT p.2 v).surface := by
  ext z
  constructor
  · exact T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v
  · intro hz
    have hq : SewingNodal (compress p) :=
      fun e ↦ (T.affineBodyCompressedParametersWith_zero_iff hT R p e).mpr (hp e)
    apply T.normalizedCenteredPhysicalRegion_nodal hT R v (compress p) hq
    change z ∈ (T.bodyDomains hT (compress p).2 v).surface
    simpa only [affineBodyCompressedParametersWith_body] using hz

theorem affineNormalizedCenteredSewingPatchWith_region_open
    (hR : T.AffineBodyRadiiRegular hT R) (v : Fin (T.edges+1)) :
    IsOpen {w : T.affineBodySource hT v | w.val ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region} := by
  let f (w : T.affineBodySource hT v) : T.affineBodySource hT v :=
    ⟨(compress w.val.1,w.val.2),by
      simpa only [affineBodyCompressedParametersWith_body] using w.property⟩
  have hF : Continuous f := by
    apply Continuous.subtype_mk
    exact ((T.affineBodyCompressedParametersWith_contDiff hT R hR.input hR.output).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)
  exact (T.normalizedCenteredPhysicalRegion_open hT R hR.input hR.output v).preimage hF

set_option maxHeartbeats 1800000 in
theorem affineNormalizedCenteredSewingPatchWith_embed_contDiffOn
    (hR : T.AffineBodyRadiiRegular hT R) (v : Fin (T.edges+1)) :
    ContDiffOn ℝ ∞ (fun w : Param × ℂ ↦ (T.affineNormalizedCenteredSewingPatchWith hT R v).embed w.1 w.2)
      (T.affineNormalizedCenteredSewingPatchWith hT R v).region := by
  let F (w : Param × ℂ) := (compress w.1,w.2)
  have hF : ContDiff ℝ ∞ F :=
    ((T.affineBodyCompressedParametersWith_contDiff hT R hR.input hR.output).comp contDiff_fst).prodMk contDiff_snd
  have hMaps : MapsTo F ((T.affineNormalizedCenteredSewingPatchWith hT R v).region)
      (T.normalizedCenteredBaseRegion hT v) := fun _ h ↦ h.1
  exact (T.contDiffOn_normalizedCenteredBaseRegion_embed hT v).comp hF.contDiffOn hMaps

/-- The actual positive gauge is the original affine normalized gauge
at the compressed physical parameter. -/
theorem affineNormalizedCenteredSewingPatchWith_eq_actual (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingPositive p) :
    EqOn ((T.affineNormalizedCenteredSewingPatchWith hT R v).embed p)
      (T.affineNormalizedBodyGauge hT v (compress p) (T.affineBodyCompressedParametersWith_positive hT R p hp)).toFun
      {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region} := by
  intro z hz
  have hSrc := T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  exact T.rawNormalizedPathEmbed_positive hT v _ _ (by
    simpa only [affineBodyCompressedParametersWith_body] using hSrc)

theorem affineNormalizedCenteredSewingPatchWith_positive_geometry (v : Fin (T.edges+1)) (p : Param)
    (hp : SewingPositive p) :
    let C := T.affineNormalizedCenteredSewingPatchWith hT R v
    let S := {z | (p,z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) S ∧ InjOn (C.embed p) S ∧
      S ⊆ (C.componentDomain p).surface ∧ MapsTo (C.embed p) S (C.parentDomain p).surface := by
  let C := T.affineNormalizedCenteredSewingPatchWith hT R v
  let S := {z | (p,z) ∈ C.region}
  let q := compress p
  have hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  let G := T.affineNormalizedBodyGauge hT v q hq
  have hEq := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp
  have hSub : S ⊆ (C.componentDomain p).surface :=
    fun _ hz ↦ T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  have hCl : S ⊆ closedDisc := fun _ hz ↦ (hSub hz).1
  refine ⟨(G.contDiffOn_closedDisc.mono hCl).congr hEq, ?_, hSub, ?_⟩
  · intro x hx y hy hxy
    exact G.inverse.1.injOn (hCl hx) (hCl hy) ((hEq hx).symm.trans (hxy.trans (hEq hy)))
  · intro z hz
    have hpR : (q,z) ∈ T.normalizedCenteredPhysicalRegion hT R v := hz
    exact ((T.normalizedCenteredBaseRegion_positive hT v q hq z).mp hpR.1).2

theorem affineNormalizedCenteredSewingPatchWith_thin_subset_region (v : Fin (T.edges+1)) :
    (T.affineNormalizedCenteredSewingPatchWith hT R v).thin ⊆ (T.affineNormalizedCenteredSewingPatchWith hT R v).region :=
  inter_subset_left

/-- The chart uses the same actual parent, with the signed compression
composed before the physical normalized coordinate chart. -/
def affineNormalizedCenteredInteriorChartWith (hR : T.AffineBodyRadiiRegular hT R) : OpenPartialHomeomorph Param (NormalizedDomain T.sewnArity) :=
  (T.affineBodyCompressionChartWith hT R hR.input hR.output).trans (T.affineNormalizedInteriorChart hT)

theorem affineNormalizedCenteredInteriorChartWith_source (hR : T.AffineBodyRadiiRegular hT R) :
    (T.affineNormalizedCenteredInteriorChartWith hT R hR).source = {p | SewingPositive p} := by
  simp only [affineNormalizedCenteredInteriorChartWith, OpenPartialHomeomorph.trans_source,
    affineNormalizedInteriorChart_source]
  have hS : (T.affineBodyCompressionChartWith hT R hR.input hR.output).source = univ := by
    unfold affineBodyCompressionChartWith movingAffineCompressionPartialHomeomorph
    rfl
  rw [hS, univ_inter]
  ext p
  change SewingPositive ((T.affineBodyCompressionChartWith hT R hR.input hR.output) p) ↔ SewingPositive p
  rw [affineBodyCompressionChartWith_apply]
  exact ⟨fun hp e ↦ (T.affineBodyCompressedParametersWith_pos_iff hT R p e).mp (hp e),
    T.affineBodyCompressedParametersWith_positive hT R p⟩

theorem affineNormalizedCenteredInteriorChartWith_apply (hR : T.AffineBodyRadiiRegular hT R) (v : Fin (T.edges+1)) (p : Param) :
    ((T.affineNormalizedCenteredInteriorChartWith hT R hR) p).val =
      (T.affineNormalizedCenteredSewingPatchWith hT R v).parentDomain p := by
  change ((T.affineNormalizedInteriorChart hT) ((T.affineBodyCompressionChartWith hT R hR.input hR.output) p)).val =
    (T.affineNormalizedBodyParent hT (compress p)).val
  rw [affineBodyCompressionChartWith_apply, affineNormalizedInteriorChart_apply]

end JainFirst.NativeInterface.V2.DomainTree

namespace JainFirst.NativeInterface.V2

/-- An actual choice of prepared radii on all stable moving body charts. -/
structure AffineCenteredRadiiProfile (O : Type) where
  radii : ∀ (T : DomainTree O) (hT : T.Valid), T.AffineBodyRadii hT
  regular : ∀ (T : DomainTree O) (hT : T.Valid), T.AffineBodyRadiiRegular hT (radii T hT)

def affineNormalizedCenteredAtlasWith {O : Type} (A : AffineCenteredRadiiProfile O)
    (q b n m : ℕ) : Set (SewingPatch O q b n m) :=
  {C | ∃ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)),
    q = T.edges ∧ b = T.bodyCount ∧ n = T.sewnArity ∧ m = T.arity v ∧
      HEq C (T.affineNormalizedCenteredSewingPatchWith hT (A.radii T hT) v)}

theorem affineNormalizedCenteredAtlasWith_forall {O : Type} (A : AffineCenteredRadiiProfile O)
    (P : ∀ q b n m, SewingPatch O q b n m → Prop)
    (h : ∀ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v)
        (T.affineNormalizedCenteredSewingPatchWith hT (A.radii T hT) v)) :
    ∀ q b n m C, C ∈ affineNormalizedCenteredAtlasWith A q b n m → P q b n m C := by
  intro q b n m C hC
  obtain ⟨T, hT, v, rfl,rfl,rfl,rfl,hEq⟩ := hC
  rw [eq_of_heq hEq]
  exact h T hT v

/-- The prepared centered atlas satisfies the local signed geometric
plumbing clauses with its actual normalized parent. -/
theorem affineNormalizedCenteredAtlasWith_realization {O : Type} (A : AffineCenteredRadiiProfile O) :
    PlumbingRealization (affineNormalizedCenteredAtlasWith A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT v
    refine ⟨T.bodyCount,T.sewnArity,T.affineNormalizedCenteredSewingPatchWith hT (A.radii T hT) v,
      ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩,rfl,?_⟩
    exact T.affineNormalizedBodySewingPatch_representsVertex hT v
  · exact affineNormalizedCenteredAtlasWith_forall A _ (fun T hT v ↦
      T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT (A.radii T hT) v)
  · exact affineNormalizedCenteredAtlasWith_forall A _ (fun T hT v ↦
      T.affineNormalizedCenteredSewingPatchWith_thin_subset_region hT (A.radii T hT) v)
  · apply affineNormalizedCenteredAtlasWith_forall A
    intro T hT v
    let R := A.radii T hT
    let hR := A.regular T hT
    refine ⟨?_,T.affineNormalizedCenteredSewingPatchWith_region_open hT R hR v,
      T.affineNormalizedCenteredSewingPatchWith_embed_contDiffOn hT R hR v,
      T.affineMarginBodySewingPatch_component_angles hT v, ?_⟩
    · intro p hp z hz
      change z ∈ {x | (p,x) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region}
      rwa [T.affineNormalizedCenteredSewingPatchWith_nodal_region hT R v p hp]
    · intro p hp
      exact ⟨_,T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp⟩

/-- The positive homeomorphism has precisely the full positive source, and
its closure contains every nonnegative corner in the prepared atlas. -/
theorem affineNormalizedCenteredAtlasWith_exactCoordinates {O : Type} (A : AffineCenteredRadiiProfile O) :
    ∀ q b n m C, C ∈ affineNormalizedCenteredAtlasWith A q b n m → q + b = n - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ C.parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ C.region → (∀ a, 0 ≤ p.1 a) → p ∈ closure e.source := by
  apply affineNormalizedCenteredAtlasWith_forall A
  intro T hT v
  let R := A.radii T hT
  let hR := A.regular T hT
  let e := T.affineNormalizedCenteredInteriorChartWith hT R hR
  have hS := T.affineNormalizedCenteredInteriorChartWith_source hT R hR
  refine ⟨T.edges_add_bodyCount hT,e,hS,?_,?_⟩
  · intro p hp
    refine ⟨?_,(T.affineNormalizedCenteredInteriorChartWith_apply hT R hR v p).symm⟩
    change p ∈ {r | SewingPositive r}
    rwa [← hS]
  · intro p _ _ hp
    rw [hS]
    exact sewingNonnegative_mem_closure_positive p hp

end JainFirst.NativeInterface.V2
