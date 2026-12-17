module

public import JainFirst.NativeInterface.V2.AffineBodyCornerMarkers
public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineBodyCornerMarkers
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! Moving parent marks in an exact corner component admit signed smooth
projective extensions using the actual directed paths. -/

open Complex Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace DomainTree

variable {O : Type}

namespace DownPath

variable {T : DomainTree O} {a v : Fin (T.edges+1)}
  (P : T.DownPath a v) (hT : T.Valid)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (u : E)
  (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
  (hr : ∀ e, ContDiff ℝ ∞ (fun s ↦ r s e))
  (hW : ∀ v, 0 < T.movingAssembledWidth hT d r v u)

include hd hr hW in
theorem withDomains_coordinate_contDiffAt (x : E → ℝ) (hx : ContDiffAt ℝ ∞ x u) :
    ContDiffAt ℝ ∞ (fun s ↦ (P.withDomains (d s)).coordinate
      (withComponentDomains_valid hT (d s)) (r s) (x s)) u := by
  induction P with
  | nil _ => exact hx
  | cons e he P ih =>
    let i : Fin (T.arity e.succ) := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (hT.1 e.succ)⟩
    have hP := contDiffAt_finiteCoordinate ((hd (T.parent e)).contDiffAt (x := u)) (T.slot e)
    have hC := contDiffAt_finiteCoordinate ((hd e.succ).contDiffAt (x := u)) i
    have hs := contDiffAt_movingEdgeDilation T hT d r u hd hr hW e
    exact hP.add (hs.mul (ih.sub hC))

include hd hr hW in
theorem withDomains_dilation_contDiffAt :
    ContDiffAt ℝ ∞ (fun s ↦ (P.withDomains (d s)).dilation
      (withComponentDomains_valid hT (d s)) (r s)) u := by
  induction P with
  | nil _ => exact contDiffAt_const
  | cons e he P ih =>
    exact (contDiffAt_movingEdgeDilation T hT d r u hd hr hW e).mul ih

/-- Reinstalling the existing domains preserves the value of a path. -/
theorem withDomains_coordinate_same (r : Fin T.edges → ℝ) (x : ℝ) :
    (P.withDomains T.domain).coordinate (withComponentDomains_valid hT T.domain) r x =
      P.coordinate hT r x := by
  have h := P.withDomains_coordinate_tendsto hT (fun _ ↦ T.domain) (fun _ ↦ r) r
    (fun _ _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) (fun _ ↦ x) x tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem withDomains_dilation_same (r : Fin T.edges → ℝ) :
    (P.withDomains T.domain).dilation (withComponentDomains_valid hT T.domain) r =
      P.dilation hT r := by
  have h := P.withDomains_dilation_tendsto hT (fun _ ↦ T.domain) (fun _ ↦ r) r
    (fun _ ↦ tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds h

end DownPath

private def ratioBoundaryPoint (a s : ℝ) : ℂ :=
  ((a : ℂ) - (s : ℂ) * I) / ((a : ℂ) + (s : ℂ) * I)

private theorem ratioBoundaryPoint_eq {a s : ℝ} (hs : s ≠ 0) :
    ratioBoundaryPoint a s = realBoundaryPoint (a / s) := by
  unfold ratioBoundaryPoint realBoundaryPoint
  rw [ofReal_div]
  have hS : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  have hNum : ((a : ℂ) / (s : ℂ) - I) * (s : ℂ) = (a : ℂ) - (s : ℂ) * I := by
    field_simp [hS]
  have hDen : ((a : ℂ) / (s : ℂ) + I) * (s : ℂ) = (a : ℂ) + (s : ℂ) * I := by
    field_simp [hS]
  rw [← hNum,← hDen,mul_div_mul_right _ _ hS]

private theorem ratioBoundaryPoint_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s : E → ℝ} {p : E}
    (ha : ContDiffAt ℝ ∞ a p) (hs : ContDiffAt ℝ ∞ s p) (h : a p ≠ 0 ∨ s p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q ↦ ratioBoundaryPoint (a q) (s q)) p := by
  have HA : ContDiffAt ℝ ∞ (fun q ↦ (a q : ℂ)) p := ofRealCLM.contDiff.contDiffAt.comp p ha
  have HS₀ : ContDiffAt ℝ ∞ (fun q ↦ (s q : ℂ)) p := ofRealCLM.contDiff.contDiffAt.comp p hs
  have hDen : (a p : ℂ) + (s p : ℂ) * I ≠ 0 := by
    intro H
    have h1 := congrArg Complex.re H
    have h2 := congrArg Complex.im H
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_zero,add_zero,zero_re] at h1
    simp only [add_im,ofReal_im,mul_im,I_im,mul_one,I_re,zero_mul,add_zero,zero_add,ofReal_re,zero_im] at h2
    exact h.elim (fun h' ↦ h' h1) (fun h' ↦ h' h2)
  have hfst : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ z.1) ((a p : ℂ),(s p : ℂ)) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hsnd : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ z.2) ((a p : ℂ),(s p : ℂ)) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have hI : AnalyticAt ℂ (fun _ : ℂ × ℂ ↦ I) ((a p : ℂ),(s p : ℂ)) := analyticAt_const
  have hsI := hsnd.mul hI
  have hn := hfst.sub hsI
  have hd := hfst.add hsI
  have H : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ ↦ (z.1 - z.2 * I) / (z.1 + z.2 * I))
      ((a p : ℂ),(s p : ℂ)) :=
    ((hn.div hd hDen).restrictScalars (𝕜 := ℝ)).contDiffAt
  exact H.comp p (HA.prodMk HS₀)

variable (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))

set_option maxHeartbeats 2700000 in
/-- Each parent boundary mark pulled back to the actual reference component
has a locally smooth continuation across the signed sewing parameters. -/
theorem affineBodyCornerMark_exists_signedSmoothOn (p : Param) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin (((U p).affineContract (hU p) p hp).contraction.tree.edges + 1)) (x : T.ExternalInput) :
    ∃ (V : Set Param) (f : Param → ℂ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ (q : Param) (hq : SewingPositive q), f q = realBoundaryPoint
        (T.affineBodyCornerPulledCoordinate hT p q hp hq v (T.affineBodyExternalIndex hT q hq x)) := by
  let A := (U p).affineContract (hU p) p hp
  let a := A.contraction.origin v
  let c (q : Param) := finiteCoordinate (d q x.val.1) x.val.2
  have hSmooth (w : Fin (T.edges+1)) : ContDiff ℝ ∞ (fun q : Param ↦ (d q w).angle) :=
    affineBody_angleFamily_smooth T hT w
  have hq (e : Fin T.edges) : ContDiff ℝ ∞ (fun q : Param ↦ q.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e).comp contDiff_fst
  have hW (w : Fin (T.edges+1)) : 0 < (U p).movingAssembledWidth (hU p) d Prod.fst w p :=
    movingAssembledWidth_pos (U p) (hU p) d Prod.fst w p hp
  have hRoute {l : Fin (T.edges+1)} (P : (U p).DownPath l a) (Q : (U p).DownPath l x.val.1)
      (hPole : Q.coordinate (hU p) p.1 (c p) - P.coordinate (hU p) p.1 0 ≠ 0 ∨
        P.dilation (hU p) p.1 ≠ 0) :
      ∃ (V : Set Param) (f : Param → ℂ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ f V ∧
        ∀ (q : Param) (hq : SewingPositive q), f q = realBoundaryPoint
          (T.affineBodyCornerPulledCoordinate hT p q hp hq v (T.affineBodyExternalIndex hT q hq x)) := by
    let s (q : Param) := (P.withDomains (d q)).dilation (hU q) q.1
    let b (q : Param) := (Q.withDomains (d q)).coordinate (hU q) q.1 (c q) -
      (P.withDomains (d q)).coordinate (hU q) q.1 0
    let Widths : Set Param := {r | ∀ w, 0 < (U p).movingAssembledWidth (hU p) d Prod.fst w r}
    have hWidths : IsOpen Widths :=
      isOpen_movingAssembledWidth_positive (U p) (hU p) d Prod.fst hSmooth hq
    have Hs (r : Param) (hr : r ∈ Widths) : ContDiffAt ℝ ∞ s r :=
      P.withDomains_dilation_contDiffAt (hU p) d Prod.fst r hSmooth hq hr
    have Hb (r : Param) (hr : r ∈ Widths) : ContDiffAt ℝ ∞ b r := by
      have hC : ContDiffAt ℝ ∞ c r :=
        contDiffAt_finiteCoordinate (hSmooth x.val.1).contDiffAt x.val.2
      have HQ := Q.withDomains_coordinate_contDiffAt (hU p) d Prod.fst r hSmooth hq hr c hC
      have HP := P.withDomains_coordinate_contDiffAt (hU p) d Prod.fst r hSmooth hq hr
        (fun _ : Param ↦ (0 : ℝ)) contDiffAt_const
      exact HQ.sub HP
    have hS₀ : s p = P.dilation (hU p) p.1 :=
      P.withDomains_dilation_same (hU p) p.1
    have hB₀ : b p = Q.coordinate (hU p) p.1 (c p) - P.coordinate (hU p) p.1 0 := by
      exact congrArg₂ Sub.sub (Q.withDomains_coordinate_same (hU p) p.1 (c p))
        (P.withDomains_coordinate_same (hU p) p.1 0)
    have hPole' : b p ≠ 0 ∨ s p ≠ 0 := by
      rwa [hS₀,hB₀]
    let V := Widths ∩ (fun r ↦ (b r,s r)) ⁻¹' ({(0,0)}ᶜ : Set (ℝ × ℝ))
    have hCont : ContinuousOn (fun r ↦ (b r,s r)) Widths := fun r hr ↦
      ((Hb r hr).prodMk (Hs r hr)).continuousAt.continuousWithinAt
    have hV : IsOpen V :=
      hCont.isOpen_inter_preimage hWidths isClosed_singleton.isOpen_compl
    have hpV : p ∈ V := by
      refine ⟨hW,?_⟩
      intro h
      change (b p,s p) = (0,0) at h
      exact hPole'.elim (fun hn ↦ hn (congrArg Prod.fst h)) (fun hn ↦ hn (congrArg Prod.snd h))
    refine ⟨V,fun q ↦ ratioBoundaryPoint (b q) (s q),hV,hpV,?_,?_⟩
    · intro r hr
      have hN : b r ≠ 0 ∨ s r ≠ 0 := by
        by_contra! h
        exact hr.2 (Prod.ext h.1 h.2)
      exact (ratioBoundaryPoint_contDiffAt (Hb r hr.1) (Hs r hr.1) hN).contDiffWithinAt
    intro q hq'
    have hS : s q ≠ 0 := ((P.withDomains (d q)).dilation_pos (hU q) q.1
      (fun e ↦ (hq' e).le) (fun e _ ↦ hq' e)).ne'
    change ratioBoundaryPoint (b q) (s q) = _
    rw [ratioBoundaryPoint_eq hS]
    congr 1
    apply (div_eq_iff hS).mpr
    have hCoord := affineBodyCornerPulledCoordinate_pathEq T hT p q hp hq' v x P Q
    have hDiff := (P.withDomains (d q)).coordinate_sub (hU q) q.1
      (T.affineBodyCornerPulledCoordinate hT p q hp hq' v (T.affineBodyExternalIndex hT q hq' x)) 0
    rw [hCoord,sub_zero] at hDiff
    exact hDiff.trans (mul_comm _ _)
  rcases externalFlag_routes (U p) (hU p) p.1 hp a x.val.1 x.val.2 x.property with H | ⟨l,P,Q,_,H⟩
  · obtain ⟨Q⟩ := H
    exact hRoute (.nil a) Q (Or.inr one_ne_zero)
  · apply hRoute P Q
    by_cases hs : P.dilation (hU p) p.1 ≠ 0
    · exact Or.inr hs
    · have h0 := not_ne_iff.mp hs
      have hC := P.coordinate_sub (hU p) p.1 ((U p).firstFiniteCoordinate (hU p) a) 0
      rw [h0,zero_mul,sub_eq_zero] at hC
      exact Or.inl (sub_ne_zero.mpr (hC ▸ H))

theorem affineBodyCornerMark_exists_signedSmooth (p : Param) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin (((U p).affineContract (hU p) p hp).contraction.tree.edges + 1)) (x : T.ExternalInput) :
    ∃ f : Param → ℂ, ContDiffAt ℝ ∞ f p ∧ ∀ (q : Param) (hq : SewingPositive q),
      f q = realBoundaryPoint
        (T.affineBodyCornerPulledCoordinate hT p q hp hq v (T.affineBodyExternalIndex hT q hq x)) := by
  obtain ⟨V,f,hV,hpV,hf,hEq⟩ := T.affineBodyCornerMark_exists_signedSmoothOn hT p hp v x
  exact ⟨f,hf.contDiffAt (hV.mem_nhds hpV),hEq⟩

end DomainTree

end JainFirst.NativeInterface.V2
