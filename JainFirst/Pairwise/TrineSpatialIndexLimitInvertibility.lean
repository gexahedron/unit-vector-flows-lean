module

public import JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Native.BlockF2CompatibleStripInverse
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Data

/-!
# Transversality and invertibility of the actual inverse-flow end planes

The native nondegenerate chord gives complementary tangent spaces after
applying the actual reverse Hamiltonian differential on the upper edge.
Conjugating by the literal fixed chord readout gives the two genuine
normalized limit planes. Their previously verified Lagrangianity then
gives a common symmetric small-weight interval of bounded inverses.
-/

public noncomputable section

open Complex Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At each corner the measured plane is the literal derivative range of
the original embedding, read in the actual normalized coordinates. -/
theorem trineSpatialIndexLimitPlane_eq_map_nativeTangent
    (f : C(Q, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
    (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (B j).support)
    (out j : Bool) (a : (B j).carrier) (ha : (B j).embedding a = f (side out, edge j)) :
    trineSpatialIndexNormalizedLimitPlanes f T A hEdge out j =
      ((B j).tangent a).map (A (side out, edge j)).toLinearMap := by
  ext x
  rw [trineSpatialIndexNormalizedLimitPlanes_mem]
  have h := tangentAt_iff_mem_tangent (B j)
    (trineArcBrane_isSmoothEmbedding j).isEmbedding.injective a ha
      ((A (side out, edge j)).symm x)
  exact h.trans (Submodule.mem_map_equiv ((B j).tangent a)
    (e := (A (side out, edge j)).toLinearEquiv) (x := x)).symm

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)

local notation "Qend" => trineSpatialIndexNormalizedLimitPlanes u.map T A (trineMaslovStripSupport u)

/-- Nondegeneracy of the actual native pair and the literal inverse-flow
normalization imply transversality of the exact measured end planes. -/
theorem trineSpatialIndexLimitPlanes_isCompl_of_nativeNondegenerate
    (hND : NondegeneratePair (I₀ := (B false).model) (I₁ := (B true).model)
      D ambientForm_nondegenerate (B false).embedding (B true).embedding (chordFlow D 0))
    (E : Bool → Fibre ≃L[ℝ] H)
    (hEnd : ∀ (out : Bool) (t : I) (w : Fibre), A (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((if out then output else input).val t) w))
    (out : Bool) : IsCompl (Qend out false) (Qend out true) := by
  let g := if out then output else input
  have hc (t : I) : u.map (side out, t) = g.val t := by
    cases out
    · exact u.atInput t
    · exact u.atOutput t
  have h₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have h₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (B false).embedding := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (B true).embedding := h₁.symm ▸ g.property.2.1
  have hab : chordFlow D 0 1 ((B false).embedding a) = (B true).embedding b := by
    rw [ha, hb]
    exact chord_eq_flow D ambientForm_nondegenerate g chordFinish
  have hCompl := chordFlowReverse_tangent_isCompl D hω hND a b hab
  have hQ₀ := trineSpatialIndexLimitPlane_eq_map_nativeTangent u.map T A (trineMaslovStripSupport u)
    out false a (ha.trans (hc chordStart).symm)
  have hQ₁ := trineSpatialIndexLimitPlane_eq_map_nativeTangent u.map T A (trineMaslovStripSupport u)
    out true b (hb.trans (hc chordFinish).symm)
  have hA₀ : (A (side out, chordStart)).toLinearMap = (E out).toLinearMap := by
    apply LinearMap.ext
    intro w
    have hw := hEnd out chordStart w
    change A (side out, chordStart) w =
      E out (mfderiv I₃ I₃ (chordFlow D 0 0) (g.val chordStart) w) at hw
    have hSelf : chordFlow D 0 0 = id := funext (chordFlow_self D 0)
    rw [hSelf, mfderiv_id] at hw
    exact hw
  let F := chordFlow D 1 0
  let L : Fibre →L[ℝ] Fibre := mfderiv I₃ I₃ F ((B true).embedding b)
  have hA₁ : (A (side out, chordFinish)).toLinearMap = (E out).toLinearMap.comp L.toLinearMap := by
    apply LinearMap.ext
    intro w
    have hw := hEnd out chordFinish w
    change A (side out, chordFinish) w = E out (mfderiv I₃ I₃ F (g.val chordFinish) w) at hw
    change A (side out, chordFinish) w = E out (L w)
    rw [hw]
    exact congrArg (E out) (congrArg (fun p ↦ (mfderiv I₃ I₃ F p w : Fibre)) hb.symm)
  have hSmooth : ContMDiff I₃ I₃ ∞ F :=
    (chordFlow_contMDiff D ambientForm_nondegenerate).comp
      ((contMDiff_const (c := (1, 0))).prodMk contMDiff_id)
  have hChain := mfderiv_comp b (hSmooth.mdifferentiableAt (by simp))
    ((trineArcBrane_isSmoothEmbedding true).contMDiff.mdifferentiableAt (by simp))
  have hRange : (mfderiv (B true).model I₃ (F ∘ (B true).embedding) b).range =
      ((B true).tangent b).map L.toLinearMap := by
    rw [hChain, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    rfl
  change IsCompl ((B false).tangent a) (mfderiv (B true).model I₃ (F ∘ (B true).embedding) b).range at hCompl
  rw [hRange] at hCompl
  change Qend out false = ((B false).tangent a).map (A (side out, chordStart)).toLinearMap at hQ₀
  change Qend out true = ((B true).tangent b).map (A (side out, chordFinish)).toLinearMap at hQ₁
  rw [hA₀] at hQ₀
  rw [hA₁, Submodule.map_comp] at hQ₁
  have hh := Submodule.isCompl_map (E out).toLinearEquiv hCompl
  rw [hQ₀, hQ₁]
  exact hh

/-- The actual ordered chord ends admit one common symmetric interval of
invertible weights, with no numerical comparison of abstract plane angles. -/
theorem exists_trineSpatial_indexLimitPlanes_smallWeight_invertible
    (hND : NondegeneratePair (I₀ := (B false).model) (I₁ := (B true).model)
      D ambientForm_nondegenerate (B false).embedding (B true).embedding (chordFlow D 0))
    (E : Bool → Fibre ≃L[ℝ] H)
    (hEnd : ∀ (out : Bool) (t : I) (w : Fibre), A (side out, t) w =
      E out (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((if out then output else input).val t) w))
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (u.map q) v w) :
    (∀ out, Disjoint (Qend out false) (Qend out true)) ∧
      ∃ κ > (0 : ℝ), ∀ (out : Bool) (η : ℝ), |η| < κ →
        (stripConstantPrincipal (stripEuclideanPrincipal 3) η
          (fun j _ ↦ Qend out j) 4).IsInvertible := by
  have hT (out : Bool) : Disjoint (Qend out false) (Qend out true) :=
    (trineSpatialIndexLimitPlanes_isCompl_of_nativeNondegenerate u T A hND E hEnd out).disjoint
  have hL (out j : Bool) : form.IsLagrangian (Qend out j) :=
    trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A (trineMaslovStripSupport u) form hAω out j
  have hB (out : Bool) : ∃ η > (0 : ℝ), ∀ δ : ℝ, |δ| < η →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ
        (fun j _ ↦ Qend out j) 4).IsInvertible := by
    have he : (fun j (_ : ℝ) ↦ if j = true then Qend out true else Qend out false) =
        (fun j (_ : ℝ) ↦ Qend out j) := by
      funext j s
      cases j <;> rfl
    rw [← he]
    exact exists_smallWeight_stripConstantPrincipal_isInvertible
      (trineMaslovStandard_compatible form hform) (hL out false) (hL out true) (hT out)
  choose η hη hI using hB
  refine ⟨hT, min (η false) (η true), lt_min (hη false) (hη true), fun out δ hδ ↦ ?_⟩
  apply hI out δ
  cases out
  · exact hδ.trans_le (min_le_left _ _)
  · exact hδ.trans_le (min_le_right _ _)

end JainFirst.Pairwise.TrineAmbient
