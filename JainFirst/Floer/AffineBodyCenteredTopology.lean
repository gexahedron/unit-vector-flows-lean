module

public import JainFirst.Floer.AffineBodyCompressionWithRadii
public import JainFirst.Floer.AffineBodyInverse
public import JainFirst.Floer.AffineCenteredCutTopology
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! The true moving positive image cover with smooth choices of all body-dependent widths. -/

public noncomputable section

open Complex Function Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) (R₀ : T.AffineBodyRadii hT)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "Q" => T.affineBodyCompressedParametersWith hT R₀
local notation "R" => (fun p : B ↦ R₀ (Prod.snd p))
local notation "D" => (fun p : B ↦ T.bodyDomains hT (Prod.snd p))
local notation "Tᵦ" => (fun p : B ↦ T.withComponentDomains (D p))
local notation "hᵦ" => (fun p : B ↦ withComponentDomains_valid hT (D p))

/-- The actual punctured source of the positive family, with its component bodies moving. -/
def affineBodyCenteredSurface : Set (B × ℂ) :=
  {w | ∃ hp : SewingPositive w.1,
    w.2 ∈ ((Tᵦ w.1).affineParentDomain (hᵦ w.1) (Q w.1) (T.affineBodyCompressedParametersWith_positive hT R₀ w.1 hp)).surface}

/-- One actual positive cut image for every parameter and actual point of the parent. -/
def affineBodyCenteredImageRegion (v : Fin (T.edges + 1)) : Set (B × ℂ) :=
  {w | ∃ hp : SewingPositive w.1,
    w.2 ∈ (Tᵦ w.1).affineCenteredImageRegion (hᵦ w.1) (R w.1) (Q w.1)
      (T.affineBodyCompressedParametersWith_positive hT R₀ w.1 hp) v}

local notation "S" => T.affineBodyCenteredSurface hT R₀
local notation "V" => T.affineBodyCenteredImageRegion hT R₀

theorem affineBodyCenteredImageRegion_slice (v : Fin (T.edges + 1)) (p : B) (hp : SewingPositive p) (y : ℂ) :
    (p,y) ∈ V v ↔ y ∈ (Tᵦ p).affineCenteredImageRegion (hᵦ p) (R p) (Q p)
      (T.affineBodyCompressedParametersWith_positive hT R₀ p hp) v :=
  ⟨fun h ↦ h.choose_spec, fun h ↦ ⟨hp,h⟩⟩

theorem affineBodyCenteredImageRegion_subset (v : Fin (T.edges + 1)) : V v ⊆ S :=
  fun _ ⟨hp,hy⟩ ↦ ⟨hp,hy.1⟩

theorem affineBodyCenteredImageRegion_cover : (⋃ v, V v) = S := by
  apply subset_antisymm (iUnion_subset (T.affineBodyCenteredImageRegion_subset hT R₀))
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  let hq := T.affineBodyCompressedParametersWith_positive hT R₀ p hp
  have hC := (Tᵦ p).affineCenteredImageRegion_cover (hᵦ p) (R p) (Q p) hq
    (T.affineBodyCompressedParametersWith_inner_lt_outer hT R₀ p hp)
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hC.symm ▸ hy)
  exact mem_iUnion.mpr ⟨v,hp,hv⟩

private def movingDistance (e : Fin T.edges) (w : B × ℂ) : ℝ :=
  ‖outputHalfPlaneCoordinate (D w.1 (T.parent e)) (T.affineBodyPathInverse hT (T.parent e) (Q w.1,w.2)) -
    (finiteCoordinate (D w.1 (T.parent e)) (T.slot e) : ℂ)‖

private def movingInner (e : Fin T.edges) (p : B) : ℝ :=
  (Tᵦ p).edgeDilation (hᵦ p) (Q p).1 e * (R p e.succ).output

private def movingOuter (e : Fin T.edges) (p : B) : ℝ := (R p (T.parent e)).input (T.slot e)

private theorem movingDistance_eq (e : Fin T.edges) (p : B) (hp : SewingPositive p) {y : ℂ}
    (hy : (p,y) ∈ S) :
    let hq := T.affineBodyCompressedParametersWith_positive hT R₀ p hp
    T.movingDistance hT R₀ e (p,y) = (Tᵦ p).affineCenteredNodeDistance (hᵦ p) (Q p) (fun e ↦ (hq e).le) e y := by
  intro hq
  change ‖outputHalfPlaneCoordinate (D p (T.parent e)) (T.affineBodyPathInverse hT (T.parent e) (Q p,y)) - _‖ = _
  rw [T.affineBodyPathInverse_eq_actual hT (T.parent e) (Q p) hq hy.choose_spec]
  rfl

variable (hInput : ∀ (v : Fin (T.edges + 1)) (j : Fin (T.arity v)),
    ContDiff ℝ ∞ (fun u ↦ (R₀ u v).input j))
  (hOutput : ∀ v : Fin (T.edges + 1), ContDiff ℝ ∞ (fun u ↦ (R₀ u v).output))

include hInput hOutput in
private theorem movingDistance_continuous (e : Fin T.edges) :
    Continuous (fun w : S ↦ T.movingDistance hT R₀ e w.val) := by
  let v := T.parent e
  let F (w : B × ℂ) : B × ℂ := (Q w.1,w.2)
  have hF : ContDiff ℝ ∞ F := ((T.affineBodyCompressedParametersWith_contDiff hT R₀ hInput hOutput).comp contDiff_fst).prodMk contDiff_snd
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨hp,hy⟩ := w.property
  let p := w.val.1
  have hq := T.affineBodyCompressedParametersWith_positive hT R₀ p hp
  have hg : ContDiffAt ℝ ∞ (T.affineBodyPathInverse hT v ∘ F) w.val :=
    (T.affineBodyPathInverse_contDiffAt hT v (Q p) hq hy).comp w.val hF.contDiffAt
  have hn : (T.affineBodyPathInverse hT v ∘ F) w.val ∈ (D p v).surface :=
    T.affineBodyPathInverse_mem_surface hT v (Q p) hq hy
  have hd : ContDiffAt ℝ ∞ (fun z : B × ℂ ↦ (D z.1 v).angle) w.val :=
    ((affineBody_angleFamily_smooth T hT v).comp contDiff_fst).contDiffAt
  have hW := contDiffAt_outputHalfPlaneCoordinate hd hg hn
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp w.val (contDiffAt_finiteCoordinate hd (T.slot e))
  exact ((hW.sub hc).continuousAt.norm).comp continuous_subtype_val.continuousAt

include hInput hOutput in
private theorem movingInner_continuous (e : Fin T.edges) :
    Continuous (fun w : S ↦ T.movingInner hT R₀ e w.val.1) := by
  let q (p : B) := (Q p).1
  have hsc (e : Fin T.edges) : ContDiff ℝ ∞ (fun p : B ↦ q p e) :=
    (sewingCoordinate_smooth T T.bodyCount e).comp (T.affineBodyCompressedParametersWith_contDiff hT R₀ hInput hOutput)
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨hp,-⟩ := w.property
  have hq := T.affineBodyCompressedParametersWith_positive hT R₀ w.val.1 hp
  have hW (v : Fin (T.edges + 1)) := movingAssembledWidth_pos T hT D q v w.val.1 (fun i ↦ (hq i).le)
  have hδ := contDiffAt_movingEdgeDilation T hT D q w.val.1 (affineBody_angleFamily_smooth T hT) hsc hW e
  have hR := ((hOutput e.succ).comp contDiff_snd).contDiffAt (x := w.val.1)
  have hBase : ContinuousAt (T.movingInner hT R₀ e) w.val.1 := (hδ.mul hR).continuousAt
  have hProj : Continuous (fun z : S ↦ z.val.1) := continuous_fst.comp continuous_subtype_val
  exact ContinuousAt.comp (g := T.movingInner hT R₀ e) (f := fun z : S ↦ z.val.1) hBase hProj.continuousAt

include hInput in
private theorem movingOuter_continuous (e : Fin T.edges) :
    Continuous (fun w : S ↦ T.movingOuter hT R₀ e w.val.1) :=
  (hInput (T.parent e) (T.slot e)).continuous.comp
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))

include hInput hOutput in
theorem affineBodyCenteredImageRegion_open (v : Fin (T.edges + 1)) :
    IsOpen {w : S | w.val ∈ V v} := by
  let O (e : Fin T.edges) : Set S := {w | T.movingDistance hT R₀ e w.val < T.movingOuter hT R₀ e w.val.1}
  let U (e : Fin T.edges) : Set S := {w | T.movingDistance hT R₀ e w.val ≤ T.movingInner hT R₀ e w.val.1}
  have hO (e : Fin T.edges) : IsOpen (O e) := isOpen_lt (T.movingDistance_continuous hT R₀ hInput hOutput e) (T.movingOuter_continuous hT R₀ hInput e)
  have hU (e : Fin T.edges) : IsClosed (U e) := isClosed_le (T.movingDistance_continuous hT R₀ hInput hOutput e) (T.movingInner_continuous hT R₀ hInput hOutput e)
  have he : {w : S | w.val ∈ V v} = T.rootedCollarRegion O U v := by
    ext w
    obtain ⟨hp,hy⟩ := w.property
    let p := w.val.1
    let hq := T.affineBodyCompressedParametersWith_positive hT R₀ p hp
    let I := (Tᵦ p).affineCenteredInnerCollar (hᵦ p) (R p) (Q p) hq
    let J := (Tᵦ p).affineCenteredOuterCollar (hᵦ p) (R p) (Q p) hq
    change (p,w.val.2) ∈ V v ↔ w ∈ T.rootedCollarRegion O U v
    rw [T.affineBodyCenteredImageRegion_slice hT R₀ v p hp w.val.2]
    have hOi (e : Fin T.edges) : w ∈ O e ↔ w.val.2 ∈ J e := by
      change T.movingDistance hT R₀ e (p,w.val.2) < _ ↔ _ ∧ _
      rw [T.movingDistance_eq hT R₀ e p hp w.property]
      exact ⟨fun h ↦ ⟨hy,h⟩, And.right⟩
    have hUi (e : Fin T.edges) : w ∈ U e ↔ w.val.2 ∈ I e := by
      change T.movingDistance hT R₀ e (p,w.val.2) ≤ _ ↔ _ ∧ _
      rw [T.movingDistance_eq hT R₀ e p hp w.property]
      exact ⟨fun h ↦ ⟨hy,h⟩, And.right⟩
    have hIn : w ∈ T.incomingCollar O v ↔ w.val.2 ∈ (Tᵦ p).incomingCollar J v := by
      cases v using Fin.cases with
      | zero => simp only [incomingCollar_zero, mem_univ]
      | succ e => simpa only [incomingCollar_succ] using hOi e
    exact ⟨fun h ↦ ⟨hIn.mpr h.2.1, fun e he hum ↦ h.2.2 e he ((hUi e).mp hum)⟩,
      fun h ↦ ⟨hy,hIn.mp h.1,fun e he hui ↦ h.2 e he ((hUi e).mpr hui)⟩⟩
  rw [he]
  exact T.rootedCollarRegion_open _ _ hO hU v

end JainFirst.NativeInterface.V2.DomainTree

