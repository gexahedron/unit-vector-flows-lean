module

public import JainFirst.Native.StripAnalysis.LocalPrincipalFrame
public import JainFirst.Native.StripAnalysis.ConstantCoreFrames
import all JainFirst.Native.StripAnalysis.ConstantCoreFrames

/-!
# Actual local boundary frames for a varying principal coefficient

The local principal straightener carries the moving real edge vectors into a
fixed complex structure. The paired boundary map then sends their span to
the model plane. All operations are smooth within the closed strip.
-/

public noncomputable section

open Function Module Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripPrincipalStraightener stripPrincipalStraightener_self
  exists_local_stripPairedBoundaryFrame stripPairedBoundaryFrame)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)

/-- Smooth vectors spanning the actual edge planes and a compatible center
frame give an exact local corner comparison for a varying principal field. -/
theorem exists_variablePrincipal_boundary_coreFrame
    (c : StripTransverseModel V) (P : PlaneField) (J : Point → Endomorphism)
    (side : Bool) (s₀ : ℝ) {U : Set Point} (hU : IsOpen U)
    (hux : (s₀, if side then (1 : ℝ) else 0) ∈ U)
    (hJ : ContDiffOn ℝ ∞ J (U ∩ Floer.closedStrip))
    (hSq : ∀ z ∈ U ∩ Floer.closedStrip, J z * J z = -1)
    {ι : Type} [Fintype ι] (b : Basis (Sum ι ι) ℝ V)
    (hb : Submodule.span ℝ (range fun i ↦ b (Sum.inl i)) = P side s₀)
    (hPair : ∀ i, J (s₀, if side then (1 : ℝ) else 0) (b (Sum.inl i)) = b (Sum.inr i))
    {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I) (u : ℝ → ι → V)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ u s i) I)
    (hu₀ : ∀ i, u s₀ i = b (Sum.inl i))
    (huP : ∀ s ∈ I, Submodule.span ℝ (range (u s)) = P side s)
    (E : V ≃L[ℝ] V)
    (hE : ∀ v, c.principal 0 (E v) = E (J (s₀, if side then (1 : ℝ) else 0) v))
    (hEP : (P side s₀).map E.toLinearMap = c.planes side s₀)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P J κ,
      F.model = c ∧ (s₀, if side then (1 : ℝ) else 0) ∈ F.region := by
  let r := stripEdgeHeight side
  let x : Point := (s₀, r)
  let g := fun s : ℝ ↦ (s, r)
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hgS (s : ℝ) : g s ∈ Floer.closedStrip := by
    cases side <;> norm_num [g, r, stripEdgeHeight, Floer.closedStrip]
  have hx : x ∈ U ∩ Floer.closedStrip := ⟨hux, hgS s₀⟩
  let J₀ := J x
  let C := fun z ↦ stripPrincipalStraightener J₀ (J z)
  let Ci := fun z ↦ (C z).inverse
  obtain ⟨O, hOU, hO, hxO, hC, hCi, hCData⟩ :=
    exists_local_stripPrincipalStraightener_closed hU J hJ hSq hx
  let I₁ := I ∩ g ⁻¹' O
  have hI₁ : IsOpen I₁ := hI.inter (hO.preimage hg.continuous)
  have hs₁ : s₀ ∈ I₁ := ⟨hs₀, hxO⟩
  let w := fun s i ↦ C (g s) (u s i)
  have hCs : ContDiffOn ℝ ∞ C (O ∩ Floer.closedStrip) := hC
  have hgI : MapsTo g I₁ (O ∩ Floer.closedStrip) := fun s hs ↦ ⟨hs.2, hgS s⟩
  have hw (i : ι) : ContDiffOn ℝ ∞ (fun s ↦ w s i) I₁ :=
    (hCs.comp hg.contDiffOn hgI).clm_apply ((hu i).mono inter_subset_left)
  have hC₀ : C x = ContinuousLinearMap.id ℝ V := stripPrincipalStraightener_self (hSq x hx)
  have hw₀ (i : ι) : w s₀ i = b (Sum.inl i) := by
    change C x (u s₀ i) = _
    rw [hC₀, ContinuousLinearMap.id_apply, hu₀]
  have hSq₀ (v : V) : J₀ (J₀ v) = -v := DFunLike.congr_fun (hSq x hx) v
  let D := fun s ↦ stripPairedBoundaryFrame b J₀ (w s)
  let Di := fun s ↦ (D s).inverse
  obtain ⟨I₂, hI₂I₁, hI₂, hs₂, hD, hDi, hDData⟩ :=
    exists_local_stripPairedBoundaryFrame b J₀ hSq₀ hPair hI₁ hs₁ w hw hw₀
  let W : Set Point := (O ∩ Prod.fst ⁻¹' I₂) ∩ {z : Point | |z.2 - r| < 1 / 2}
  have hW : IsOpen W := (hO.inter (hI₂.preimage continuous_fst)).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hxW : x ∈ W := ⟨⟨hxO, hs₂⟩, by change |r - r| < 1 / 2; simp⟩
  let A := fun z : Point ↦ E.toContinuousLinearMap.comp ((Di z.1).comp (C z))
  let B := fun z : Point ↦ (Ci z).comp ((D z.1).comp E.symm.toContinuousLinearMap)
  have hWOC : W ∩ Floer.closedStrip ⊆ O ∩ Floer.closedStrip := fun _ hz ↦ ⟨hz.1.1.1, hz.2⟩
  have hDW : ContDiffOn ℝ ∞ (D ∘ Prod.fst) (W ∩ Floer.closedStrip) :=
    (show ContDiffOn ℝ ∞ D I₂ from hD).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1.1.2)
  have hDiW : ContDiffOn ℝ ∞ (Di ∘ Prod.fst) (W ∩ Floer.closedStrip) :=
    (show ContDiffOn ℝ ∞ Di I₂ from hDi).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1.1.2)
  have hA : ContDiffOn ℝ ∞ A (W ∩ Floer.closedStrip) :=
    contDiffOn_const.clm_comp (hDiW.clm_comp (hCs.mono hWOC))
  have hB : ContDiffOn ℝ ∞ B (W ∩ Floer.closedStrip) :=
    (hCi.mono hWOC).clm_comp (hDW.clm_comp contDiffOn_const)
  have hInv (z : Point) (hz : z ∈ W ∩ Floer.closedStrip) :
      LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) := by
    have hCz := hCData z (hWOC hz)
    have hDz := hDData z.1 hz.1.1.2
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · change Ci z (D z.1 (E.symm (E (Di z.1 (C z v))))) = v
      rw [E.symm_apply_apply, hDz.2.1 (C z v), hCz.1 v]
    · change E (Di z.1 (C z (Ci z (D z.1 (E.symm v))))) = v
      rw [hCz.2.1 _, hDz.1 _, E.apply_symm_apply]
  have hInt (z : Point) (hz : z ∈ W ∩ Floer.closedStrip) (v : V) :
      c.principal z (A z v) = A z (J z v) := by
    have hCz := hCData z (hWOC hz)
    have hDz := hDData z.1 hz.1.1.2
    have hDC (v : V) : J₀ (D z.1 v) = D z.1 (J₀ v) := DFunLike.congr_fun hDz.2.2.1 v
    have hDiC (v : V) : J₀ (Di z.1 v) = Di z.1 (J₀ v) := by
      apply hDz.1.injective
      rw [← hDC, hDz.2.1 v, hDz.2.1 (J₀ v)]
    have hE' (v : V) : c.principal 0 (E v) = E (J₀ v) := hE v
    have hCComm : J₀ (C z v) = C z (J z v) := hCz.2.2 v
    change c.principal 0 (E (Di z.1 (C z v))) = E (Di z.1 (C z (J z v)))
    rw [hE', hDiC, hCComm]
  have hside (d : Bool) (s : ℝ) (hs : (s, stripEdgeHeight d) ∈ W) : d = side := by
    have h : |stripEdgeHeight d - stripEdgeHeight side| < (1 / 2 : ℝ) := hs.2
    cases d <;> cases side <;> first | rfl | norm_num [stripEdgeHeight] at h
  have hMaps (d : Bool) (s : ℝ) (hs : (s, stripEdgeHeight d) ∈ W) :
      MapsTo (A (s, stripEdgeHeight d)) (P d s) (c.planes d s) ∧
        MapsTo (B (s, stripEdgeHeight d)) (c.planes d s) (P d s) := by
    have he := hside d s hs
    subst d
    let z := g s
    have hz : z ∈ W ∩ Floer.closedStrip := ⟨hs, hgS s⟩
    have hsi : s ∈ I₂ := hs.1.2
    have hMap : (P side s).map (C z).toLinearMap = (P side s₀).map (D s).toLinearMap := by
      have hCD : (P side s).map (C z).toLinearMap = Submodule.span ℝ (range (w s)) := by
        rw [← huP s (hI₂I₁ hsi).1, Submodule.map_span, ← range_comp]
        rfl
      rw [hCD, ← hb]
      exact (hDData s hsi).2.2.2.symm
    have hDiD : (Di s).toLinearMap.comp (D s).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (hDData s hsi).1 v
    have hDiMap : ((P side s₀).map (D s).toLinearMap).map (Di s).toLinearMap = P side s₀ := by
      rw [← Submodule.map_comp, hDiD, Submodule.map_id]
    have hAP : (P side s).map (A z).toLinearMap = c.planes side s := by
      change (P side s).map (E.toLinearMap.comp
        ((Di s).toLinearMap.comp (C z).toLinearMap)) = c.planes side s₀
      rw [Submodule.map_comp, Submodule.map_comp, hMap, hDiMap]
      exact hEP
    refine ⟨fun v hv ↦ hAP ▸ ⟨v, hv, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨q, hq, hqv⟩ := hAP.symm ▸ hv
    change A z q = v at hqv
    change B z v ∈ P side s
    rw [← hqv, (hInv z hz).1 q]
    exact hq
  obtain ⟨F, hFc, hFx, _⟩ := exists_stripTransverseLocalFrame_of_coreRegion c P J hW hxW
    A B hA hB hInv hInt
    (fun s ↦ ⟨fun h ↦ (hMaps false s h).1, fun h ↦ (hMaps true s h).1⟩)
    (fun s ↦ ⟨fun h ↦ (hMaps false s h).2, fun h ↦ (hMaps true s h).2⟩) hκ
  exact ⟨F, hFc, hFx⟩

end JainFirst.Native.StripAnalysis
