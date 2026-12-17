module

public import JainFirst.NativeInterface.V2.AffineSignedFibreFrames
public import JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineSignedFibreFrames
import all JainFirst.NativeInterface.V2.AffineSignedCornerMarks
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The source point in a corner component's fixed output frame extends
smoothly in the signed sewing coordinates, including the moving bodies. -/

open Complex Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))

variable (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (v : Fin (T.edges+1))
local notation "A" => affineContract (U p) (hU p) p hp
local notation "W" => EdgeSetContraction.tree (AffineContraction.contraction A)
local notation "w" => EdgeSetContraction.vertex (AffineContraction.contraction A) v

set_option maxHeartbeats 3600000 in
/-- The same actual positive marked gauge gives a signed smooth source
coordinate on the limiting component, with its exact fibre value at the corner. -/
theorem affineBodyCornerSourceCoordinate_exists_signedSmoothOn {z : ℂ} (hz : z ∈ (d p v).surface) :
    ∃ (V : Set (Param × ℂ)) (F : Param × ℂ → ℂ), IsOpen V ∧ (p,z) ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      (∀ y ∈ (d p v).surface, F (p,y) = outputHalfPlaneCoordinate ((W).domain w) (((A).gauge v).toFun y)) ∧
      ∀ (q : Param) (hq : SewingPositive q) (y : ℂ), y ∈ (d q v).surface →
        F (q,y) = outputHalfPlaneCoordinate ((W).domain w)
          ((T.affineBodyCornerGauge hT p q hp hq w).invFun ((T.affineBodyPositiveGauge hT q hq v).toFun y)) := by
  obtain ⟨P,hP⟩ := EdgeSetContraction.exists_fibreDownPath (T := U p) (hT := hU p)
    (AffineContraction.contraction A) v
  let s (q : Param) := (P.withDomains (d q)).dilation (hU q) q.1
  let t (q : Param) := (P.withDomains (d q)).coordinate (hU q) q.1 0
  let F (r : Param × ℂ) := ((s r.1 : ℝ) : ℂ) * outputHalfPlaneCoordinate (d r.1 v) r.2 + (t r.1 : ℂ)
  have hd (a : Fin (T.edges+1)) : ContDiff ℝ ∞ (fun q : Param ↦ (d q a).angle) :=
    affineBody_angleFamily_smooth T hT a
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun q : Param ↦ q.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  have hW (a : Fin (T.edges+1)) : 0 < (U p).movingAssembledWidth (hU p) d Prod.fst a p :=
    movingAssembledWidth_pos (U p) (hU p) d Prod.fst a p hp
  let Widths : Set Param := {r | ∀ a, 0 < (U p).movingAssembledWidth (hU p) d Prod.fst a r}
  let rot (r : Param × ℂ) := (outputFrame (d r.1 v)).toFun r.2
  let V := (Widths ×ˢ (univ : Set ℂ)) ∩ rot ⁻¹' ({(1 : ℂ)}ᶜ : Set ℂ)
  have hWidth : IsOpen Widths := isOpen_movingAssembledWidth_positive (U p) (hU p) d Prod.fst hd hq
  have hRot : ContDiff ℝ ∞ rot := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    exact contDiffAt_outputFrame_map ((hd v).contDiffAt.comp r contDiff_fst.contDiffAt) contDiff_snd.contDiffAt
  have hV : IsOpen V :=
    (hWidth.prod isOpen_univ).inter (isClosed_singleton.isOpen_compl.preimage hRot.continuous)
  have hMem : (p,z) ∈ V := by
    refine ⟨⟨hW,mem_univ z⟩,?_⟩
    exact (outputFrame_on_surface hz).2
  have hS (r : Param) (hr : r ∈ Widths) : ContDiffAt ℝ ∞ s r :=
    P.withDomains_dilation_contDiffAt (hU p) d Prod.fst r hd hq hr
  have hT' (r : Param) (hr : r ∈ Widths) : ContDiffAt ℝ ∞ t r :=
    P.withDomains_coordinate_contDiffAt (hU p) d Prod.fst r hd hq hr
      (fun _ : Param ↦ (0 : ℝ)) contDiffAt_const
  have hReal (r : Param × ℂ) (m : Param → ℝ) (hm : ContDiffAt ℝ ∞ m r.1) :
      ContDiffAt ℝ ∞ (fun r : Param × ℂ ↦ (m r.1 : ℂ)) r :=
    ofRealCLM.contDiff.contDiffAt.comp r (hm.comp r contDiff_fst.contDiffAt)
  refine ⟨V,F,hV,hMem,?_,?_⟩
  · intro r hr
    have hR : rot r ≠ 1 := hr.2
    have hFrame : ContDiffAt ℝ ∞ (fun s : Param × ℂ ↦ outputHalfPlaneCoordinate (d s.1 v) s.2) r :=
      (contDiffAt_inverseCayley hR).comp r hRot.contDiffAt
    exact (((hReal r s (hS r.1 hr.1.1)).mul hFrame).add (hReal r t (hT' r.1 hr.1.1))).contDiffWithinAt
  have hs₀ : s p = P.dilation (hU p) p.1 := P.withDomains_dilation_same (hU p) p.1
  have ht₀ : t p = P.coordinate (hU p) p.1 0 := P.withDomains_coordinate_same (hU p) p.1 0
  let a₀ := (A).contraction.origin w
  have hAt : ∀ y : ℂ, outputHalfPlaneCoordinate ((W).domain w) (((A).gauge a₀).toFun y) =
      outputHalfPlaneCoordinate (d p a₀) y := by
    intro y
    unfold outputHalfPlaneCoordinate
    exact congrArg inverseCayley (affineContract_origin_frame (U p) (hU p) p hp w y)
  constructor
  · intro z hz
    let y := ((A).gauge a₀).invFun (((A).gauge v).toFun z)
    have he := ((A).gauge a₀).inverse.2 (((A).gauge v).mapsTo_closed hz.1)
    change ((A).gauge a₀).toFun y = ((A).gauge v).toFun z at he
    have hPos : ∀ e ∈ P.edges, 0 < p.1 e := fun e he' ↦ lt_of_le_of_ne (hp e)
      (fun hn ↦ hP e he' hn.symm)
    have h := DownPath.affineRelative_outputCoordinate (U p) (hU p) p hp P hPos hz.1
      (fun hn ↦ hz.2 ⟨0,hn.symm⟩)
    rw [← he,hAt]
    change ((s p : ℝ) : ℂ) * outputHalfPlaneCoordinate (d p v) z + (t p : ℂ) =
      outputHalfPlaneCoordinate (d p a₀) y
    rw [hs₀,ht₀]
    exact h.symm
  · intro q hq' y hy
    let B := (U q).affineContract (hU q) q (fun e ↦ (hq' e).le)
    let Q := P.withDomains (d q)
    let r := (B.gauge a₀).invFun ((B.gauge v).toFun y)
    have h := DownPath.affineRelative_outputCoordinate (U q) (hU q) q (fun e ↦ (hq' e).le) Q
      (fun e _ ↦ hq' e) hy.1 (fun hn ↦ hy.2 ⟨0,hn.symm⟩)
    change F (q,y) = outputHalfPlaneCoordinate ((W).domain w) (((A).gauge a₀).toFun r)
    rw [hAt]
    have hSame : outputFrame (d p a₀) = outputFrame (d q a₀) :=
      (T.bodyDomains_outputFrame hT p.2 a₀).trans (T.bodyDomains_outputFrame hT q.2 a₀).symm
    unfold outputHalfPlaneCoordinate
    rw [hSame]
    exact h.symm

theorem affineBodyCornerSourceCoordinate_exists_signedSmooth {z : ℂ} (hz : z ∈ (d p v).surface) :
    ∃ F : Param × ℂ → ℂ, ContDiffAt ℝ ∞ F (p,z) ∧
      (∀ y ∈ (d p v).surface, F (p,y) = outputHalfPlaneCoordinate ((W).domain w) (((A).gauge v).toFun y)) ∧
      ∀ (q : Param) (hq : SewingPositive q) (y : ℂ), y ∈ (d q v).surface →
        F (q,y) = outputHalfPlaneCoordinate ((W).domain w)
          ((T.affineBodyCornerGauge hT p q hp hq w).invFun ((T.affineBodyPositiveGauge hT q hq v).toFun y)) := by
  obtain ⟨V,F,hV,hpV,hF,hBase,hEq⟩ := T.affineBodyCornerSourceCoordinate_exists_signedSmoothOn hT p hp v hz
  exact ⟨F,hF.contDiffAt (hV.mem_nhds hpV),hBase,hEq⟩

end JainFirst.NativeInterface.V2.DomainTree
