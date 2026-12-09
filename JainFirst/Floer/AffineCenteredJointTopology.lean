module

public import JainFirst.Floer.AffineCenteredCutTopology
public import JainFirst.Floer.AffinePositivePathInverse
public import JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.Coherence

/-! The actual centered cut images are relatively open jointly after smooth compression. -/

public noncomputable section

open Complex Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)

local notation "P" => SewingParameters T.edges b
local notation "q" => T.affineMarginSewingParameters hT R

/-- The actual positive parent after parameter compression. -/
def compressedAffinePositiveSurface (b : ℕ) : Set (SewingParameters T.edges b × ℂ) :=
  {w | ∃ hp : SewingPositive w.1,
    w.2 ∈ (T.affineParentDomain hT (q w.1) (T.affineMarginSewingParameters_positive hT R w.1 hp)).surface}

local notation "S" => T.compressedAffinePositiveSurface hT R b

private def compressedNodeDistance (e : Fin T.edges) (w : P × ℂ) : ℝ :=
  let d := T.domain (T.parent e)
  ‖outputHalfPlaneCoordinate d (T.affinePathInverse hT (T.parent e) (q w.1,w.2)) - (finiteCoordinate d (T.slot e) : ℂ)‖

private def compressedInnerRadius (e : Fin T.edges) (w : P × ℂ) : ℝ :=
  T.edgeDilation hT (q w.1).1 e * (R e.succ).output

private theorem compressedNodeDistance_eq (e : Fin T.edges) (w : P × ℂ) (hp : SewingPositive w.1)
    (hz : w.2 ∈ (T.affineParentDomain hT (q w.1) (T.affineMarginSewingParameters_positive hT R w.1 hp)).surface) :
    T.compressedNodeDistance hT R e w =
      T.affineCenteredNodeDistance hT (q w.1) (fun f ↦ (T.affineMarginSewingParameters_positive hT R w.1 hp f).le) e w.2 := by
  unfold compressedNodeDistance affineCenteredNodeDistance
  rw [T.affinePathInverse_eq_actual hT _ _ _ hz]

private theorem compressedNodeDistance_continuous (e : Fin T.edges) :
    Continuous (fun w : S ↦ T.compressedNodeDistance hT R e w.val) := by
  let v := T.parent e
  let d := T.domain v
  let F (w : P × ℂ) : P × ℂ := (q w.1,w.2)
  have hF : ContDiff ℝ ∞ F := ((T.affineMarginSewingParameters_contDiff hT R).comp contDiff_fst).prodMk contDiff_snd
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨hp,hz⟩ := w.property
  let p := q w.val.1
  have hq := T.affineMarginSewingParameters_positive hT R w.val.1 hp
  have hg : ContDiffAt ℝ ∞ (T.affinePathInverse hT v ∘ F) w.val :=
    (T.affinePathInverse_contDiffAt hT p hq v hz).comp w.val hF.contDiffAt
  have hZ : (T.affinePathInverse hT v ∘ F) w.val ∈ d.surface := by
    change T.affinePathInverse hT v (p,w.val.2) ∈ d.surface
    rw [T.affinePathInverse_eq_actual hT p hq v hz]
    exact T.affineContract_inverse_maps_surface hT p (fun e ↦ (hq e).le) v
      (by rwa [T.fibreSurface_eq_positiveSurface hT p hq v])
  have hW := contDiffAt_outputHalfPlaneCoordinate (d := fun _ : P × ℂ ↦ d) contDiffAt_const hg hZ
  change ContinuousAt ((fun u : P × ℂ ↦ T.compressedNodeDistance hT R e u) ∘ Subtype.val) w
  exact ((hW.sub contDiffAt_const).continuousAt.norm).comp (x := w) continuous_subtype_val.continuousAt

private theorem compressedInnerRadius_continuous (e : Fin T.edges) :
    Continuous (fun w : S ↦ T.compressedInnerRadius hT R e w.val) := by
  let F (w : P × ℂ) := (q w.1).1
  have hF : ContDiff ℝ ∞ F := contDiff_fst.comp ((T.affineMarginSewingParameters_contDiff hT R).comp contDiff_fst)
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨hp,_⟩ := w.property
  have hq := T.affineMarginSewingParameters_positive hT R w.val.1 hp
  have hδ := (T.edgeDilation_contDiffAt hT (F w.val) (fun e ↦ (hq e).le) e).comp w.val hF.contDiffAt
  change ContinuousAt ((fun u : P × ℂ ↦ T.compressedInnerRadius hT R e u) ∘ Subtype.val) w
  exact (hδ.mul contDiffAt_const).continuousAt.comp (x := w) continuous_subtype_val.continuousAt

private def totalOuter (e : Fin T.edges) : Set S :=
  {w | T.compressedNodeDistance hT R e w.val < T.affineEdgeOuterRadius hT R e}

private def totalInner (e : Fin T.edges) : Set S :=
  {w | T.compressedNodeDistance hT R e w.val ≤ T.compressedInnerRadius hT R e w.val}

/-- The actual image regions as subsets of the joint positive parameter-source space. -/
def compressedCenteredImageRegion (v : Fin (T.edges + 1)) : Set (P × ℂ) :=
  {w | ∃ h : w ∈ S, ⟨w,h⟩ ∈ T.rootedCollarRegion (T.totalOuter hT R) (T.totalInner hT R) v}

theorem compressedCenteredImageRegion_cover : (⋃ v, T.compressedCenteredImageRegion hT R v) = S := by
  have hs (v : Fin (T.edges + 1)) : T.compressedCenteredImageRegion hT R v ⊆ S := fun _ h ↦ h.1
  apply subset_antisymm (iUnion_subset hs)
  intro w hw
  have hI (e : Fin T.edges) : T.totalInner hT R (b := b) e ⊆ T.totalOuter hT R (b := b) e := by
    intro u hu
    obtain ⟨hp,_⟩ := u.property
    exact hu.trans_lt (T.affineMarginSewingParameters_inner_lt_outer hT R u.val.1 hp e)
  have hC := T.rootedCollarRegion_cover (T.totalOuter hT R (b := b)) (T.totalInner hT R (b := b)) hT hI
  have hW : (⟨w,hw⟩ : S) ∈ ⋃ v, T.rootedCollarRegion (T.totalOuter hT R) (T.totalInner hT R) v := by
    rw [hC]
    exact mem_univ _
  obtain ⟨v,hv⟩ := mem_iUnion.mp hW
  exact mem_iUnion.mpr ⟨v,hw,hv⟩

theorem compressedCenteredImageRegion_open (v : Fin (T.edges + 1)) :
    IsOpen {w : S | w.val ∈ T.compressedCenteredImageRegion hT R v} := by
  have hO (e : Fin T.edges) : IsOpen (T.totalOuter hT R (b := b) e) :=
    isOpen_lt (T.compressedNodeDistance_continuous hT R e) continuous_const
  have hI (e : Fin T.edges) : IsClosed (T.totalInner hT R (b := b) e) :=
    isClosed_le (T.compressedNodeDistance_continuous hT R e) (T.compressedInnerRadius_continuous hT R e)
  have heq : {w : S | w.val ∈ T.compressedCenteredImageRegion hT R v} =
      T.rootedCollarRegion (T.totalOuter hT R) (T.totalInner hT R) v := by
    ext w
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property,h⟩⟩
  rw [heq]
  exact T.rootedCollarRegion_open _ _ hO hI v

theorem compressedCenteredImageRegion_slice (v : Fin (T.edges + 1)) (p : P) (hp : SewingPositive p) (y : ℂ) :
    (p,y) ∈ T.compressedCenteredImageRegion hT R v ↔
      y ∈ T.affineCenteredImageRegion hT R (q p) (T.affineMarginSewingParameters_positive hT R p hp) v := by
  let hq := T.affineMarginSewingParameters_positive hT R p hp
  have hLocal (hy : y ∈ (T.affineParentDomain hT (q p) hq).surface) :
      let w : S := ⟨(p,y),hp,hy⟩
      w ∈ T.rootedCollarRegion (T.totalOuter hT R) (T.totalInner hT R) v ↔
        y ∈ T.affineCenteredImageRegion hT R (q p) hq v := by
    intro w
    have hO (e : Fin T.edges) : w ∈ T.totalOuter hT R e ↔ y ∈ T.affineCenteredOuterCollar hT R (q p) hq e := by
      change T.compressedNodeDistance hT R e (p,y) < _ ↔ y ∈ (T.affineParentDomain hT (q p) hq).surface ∧ _
      rw [T.compressedNodeDistance_eq hT R e (p,y) hp hy]
      exact ⟨fun h ↦ ⟨hy,h⟩, And.right⟩
    have hI (e : Fin T.edges) : w ∈ T.totalInner hT R e ↔ y ∈ T.affineCenteredInnerCollar hT R (q p) hq e := by
      change T.compressedNodeDistance hT R e (p,y) ≤ _ ↔ y ∈ (T.affineParentDomain hT (q p) hq).surface ∧ _
      rw [T.compressedNodeDistance_eq hT R e (p,y) hp hy]
      exact ⟨fun h ↦ ⟨hy,h⟩, And.right⟩
    have hA : w ∈ T.incomingCollar (T.totalOuter hT R) v ↔
        y ∈ T.incomingCollar (T.affineCenteredOuterCollar hT R (q p) hq) v := by
      cases v using Fin.cases
      · simp
      · rename_i e
        simpa only [incomingCollar_succ] using hO e
    exact ⟨fun h ↦ ⟨hy,hA.mp h.1,fun e he he' ↦ h.2 e he ((hI e).mpr he')⟩,
      fun h ↦ ⟨hA.mpr h.2.1,fun e he he' ↦ h.2.2 e he ((hI e).mp he')⟩⟩
  constructor
  · rintro ⟨⟨_,hy⟩,h⟩
    exact (hLocal hy).mp h
  · intro h
    exact ⟨⟨hp,h.1⟩,(hLocal h.1).mpr h⟩

end JainFirst.NativeInterface.V2.DomainTree
