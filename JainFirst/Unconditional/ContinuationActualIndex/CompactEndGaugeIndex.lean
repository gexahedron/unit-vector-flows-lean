module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSigned
public import JainFirst.Unconditional.ContinuationActualIndex.ActualPositiveWeightContraction
import all JainFirst.Native.StripAnalysis.CayleyPrincipalIndex
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! Reduce the original weighted compact strip to the constant principal with its actual transported Lagrangian paths. The endpoint tests use the given spectral gaps at every signed slope. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open TauCeti
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => (ite (d = true) chordFinish chordStart)

open NativeInterface.V2 Native.Slice.Block
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable [FiniteDimensional ℝ V]

local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

set_option maxHeartbeats 6500000

theorem index_of_attachments
    (σ : SymplecticForm V) (J : C(Square, AlmostComplexStructure V))
    (hComp : ∀ q, σ.Compatible (J q))
    (J₀ : AlmostComplexStructure V) (h₀ : σ.Compatible J₀)
    (P : Planes) (Q : Bool → Bool → Submodule ℝ V)
    (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (X : Bool → ℝ → Endo) (XEnd : Bool → Bool → Endo)
    (hX : ∀ b, ContDiff ℝ ∞ (X b))
    (hP : ∀ b s, (X b s).range = P b s)
    (hQ : ∀ d b, (XEnd d b).range = Q d b)
    (hId : ∀ b s x, X b s (X b s x) = X b s x)
    (hEndId : ∀ d b x, XEnd d b (XEnd d b x) = XEnd d b x)
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖X b s - XEnd d b‖ + ‖deriv (X b) s‖ ≤ C * Real.exp (-r * |s|))
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip)
    (Jp S : Point → Endo) (hJp : ContinuousOn Jp closedStrip) (hS : ContinuousOn S closedStrip)
    (hJ : ∀ z ∈ closedStrip, ∀ x, Jp z x = J (stripParameter z.1,chordParameter z.2) x)
    (JEnd SEnd : Bool → ℝ → Endo)
    (hJE : ∀ d, ContDiffOn ℝ ∞ (JEnd d) Width)
    (hFace : ∀ d t, t ∈ Width → ∀ x, JEnd d t x = J (face d,chordParameter t) x)
    (hCoeffRate : ∀ b, ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail b, ∀ t ∈ Width,
      ‖Jp (s,t) - JEnd b t‖ + ‖S (s,t) - SEnd b t‖ ≤ C * Real.exp (-r * |s|))
    (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + Jp z q.2.2 + S z q.1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (F : ∀ d, NormalizedEndAttachment δ (Q d false) (Q d true) (JEnd d) (SEnd d))
    (hσ : ∀ d t, t ∈ Width → ∀ v w, σ (based (F d) t v) (based (F d) t w) = σ v w) :
    let g (d : Bool) := based (F d)
    let P' := traces g P
    let Q' := ends g Q
    let L' := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P' 4
    (stripJetOperator δ P 4 M).IsFredholm ∧ L'.IsFredholm ∧
      (stripJetOperator δ P 4 M).index = L'.index ∧
      (∀ b s, σ.IsLagrangian (P' b s)) ∧ (∀ d b, σ.IsLagrangian (Q' d b)) ∧
      (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
      ∃ (Y : Bool → ℝ → Endo) (YEnd : Bool → Bool → Endo),
        (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YEnd d b).range = Q' d b) ∧
        (∀ b s x, Y b s (Y b s x) = Y b s x) ∧
        (∀ d b x, YEnd d b (YEnd d b x) = YEnd d b x) ∧
        (∀ b, ContDiff ℝ ∞ (Y b)) ∧
        ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
          ‖Y b s - YEnd d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|) := by
  intro g P' Q' L'
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hz (d : Bool) := based_zero (F d)
  have hg (d : Bool) := based_smooth (F d)
  have hi (d : Bool) := based_inv_smooth (F d)
  obtain ⟨A,B,hA,_hB,hBA,hAB⟩ := exists_stripMaps g hg hi P
  obtain ⟨K,hK,hKs,hJK,hSide⟩ := exists_principal g hz hg hi σ hσ J hComp hJs
  obtain ⟨Y,Ye,hY,hYe,hYi,hYei,hYs,hYr⟩ :=
    exists_projectors g hz hg hi P Q X XEnd hX hP hQ hId hEndId hRate
  have hp (b : Bool) (s : ℝ) : σ.IsLagrangian (P' b s) :=
    lagrangian_comap σ (gauge g (s,edge b))
      (map_preserves (fun x y ↦ σ x y) g hσ _ (edge_mem b)) (P b s) (hLag b s)
  have hq (d b : Bool) : σ.IsLagrangian (Q' d b) :=
    lagrangian_comap σ (g d (edge b)) (hσ d _ (edge_mem b)) (Q d b) (hQLag d b)
  have htr (d : Bool) : Disjoint (Q' d false) (Q' d true) := based_disjoint (F d) hδ
  choose E hE he hCancel using fun d ↦ exists_cancelling_extension (F d)
  have hPlat (d : Bool) : ∀ᶠ s in tail d, ∀ t ∈ Width, A.toFun (s,t) = E d t := by
    filter_upwards [on_tails g hz d] with s hs t ht
    rw [hA,he d t ht,map,hs t]
  have hInter (z : Point) (h : z ∈ openStrip) (v : V) :
      Jp z (A.toFun z v) = A.toFun z (K (stripParameter z.1,chordParameter z.2) v) := by
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self h
    rw [hA,hJ z hc]
    exact hJK z hc v
  have hSigned (d : Bool) (a : ℝ) (ha : |a| ≤ δ) (N : Lp Symbol ∞ ν)
      (hN : ∀ᵐ z ∂ν, ∀ x : Jet, N z x = x.2.1 +
        (K (face d,chordParameter z.2)).toLinearMap.toContinuousLinearMap x.2.2) :
      (stripJetOperator 0 (fun b _ ↦ Q' d b) 4 (stripDirectionalSymbol N a)).IsInvertible := by
    let W (t : ℝ) := (K (face d,chordParameter t)).toLinearMap.toContinuousLinearMap
    have hw (t : ℝ) (ht : t ∈ Width) (x : V) :
        JEnd d t (g d t x) = g d t (W t x) := by
      have hcoe : (chordParameter t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
      change JEnd d t (g d t x) = g d t (K (face d,chordParameter t) x)
      rw [hFace d t ht,hSide,AlmostComplexStructure.transport_apply,hcoe]
      exact ((g d t).apply_symm_apply _).symm
    have hb (b : Bool) : Q' d b = if b = true then
        (Q d true).comap (g d 1).toLinearMap else (Q d false).comap (g d 0).toLinearMap := by
      cases b <;> rfl
    have hb' : (fun b (_ : ℝ) ↦ Q' d b) = (fun b (_ : ℝ) ↦ if b = true then
        (Q d true).comap (g d 1).toLinearMap else (Q d false).comap (g d 0).toLinearMap) :=
      funext fun b ↦ funext fun _ ↦ hb b
    rw [hb']
    exact based_signed (F d) (hJE d) W hw a ha N hN
  obtain ⟨hf,hIndex,hf'⟩ := actualRetainedWeight_index_of_gaugedCompactifiedPrincipal
    σ K hK J₀ h₀ P P' hp Y Q' Ye hY hYe hYi hYei hYs hq htr hr hYr
    A B hBA hAB hKs Jp S hJp hS hInter E JEnd SEnd hE hPlat hCancel hCoeffRate M hM hδ hSigned
  exact ⟨hf,hf',hIndex,hp,hq,htr,Y,Ye,hY,hYe,hYi,hYei,hYs,hYr⟩

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
