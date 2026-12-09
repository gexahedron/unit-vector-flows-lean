module

public import JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
public import JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundDiscNativeSmoothCore
public import JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.NativeInterface.V2.Tube
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearizationTrine

/-!
# Literal native tubular realization for the fixed round trine

Use the verified native/weak equivalence whose inverse writes the exact
three Cartesian slots. Thus the same physical interpolating tube and
actual weak graph are attached to the original native jet completion,
with its dense represented smooth core and literal continuous extension.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 5200000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The fixed physical round trine chart gives the native
`TubularChartRealization` on its exact compact-disc completion, with an
open true neighbourhood and a dense represented smooth core. -/
theorem exists_roundTrineDiscNativeTubularRealization (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup) :
    ∃ (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
      (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V)) (r : ℝ)
      (U core : Set (RoundTrineDiscAmbientGraph (q := q) i))
      (map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0 ∧
      (∀ ξ ∈ e.source, roundTrineDiscFlattenedGraph hq i (e ξ).val = ξ.val) ∧
      U = (roundTrineDiscAmbientWeakEquiv hq i) ⁻¹' e.source ∧
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      map 0 = (fun z ↦ triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))) ∧
      TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞)
        (surfaceJet compactDiscNorm closedDisc) (ContinuousLinearMap.id ℝ _)
        (RoundTrineDiscAmbientGraph (q := q) i).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core map ∧
      (∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (map x) closedDisc) ∧
      (∀ x ∈ U, ∀ z : K,
        map x z ∈ (trineRotatedAffineChart i g).source ∧
        trineRotatedAffineChart i g (map x z) =
          representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z) ∧
      0 < r ∧ (∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p)) ∧
      ContDiffOn ℝ ∞ d.symm d.target ∧
      (∀ z ∈ closedDisc, ∀ s ∈ ball (0 : V) r, (z, s) ∈ d.target) ∧
      ∀ x ∈ U, ∀ z : K,
        let s := representativeL hq (roundTrineDiscAmbientWeakEquiv hq i x).val z
        s ∈ ball (0 : V) r ∧ map x z = (trineRotatedAffineChart i g).symm
          (triangleDiscCoordinates i z + (d.symm (z, s)).2) := by
  classical
  obtain ⟨e, r, t, d, he₀, he, heC, heD, heFlat, hr, htC, htInj, hd, hdC, htRead, hGraph⟩ :=
    exists_roundTrineDiscPhysicalGraphChart hq i g
  let ψ := trineRotatedAffineChart i g
  let X := RoundTrineDiscAmbientGraph (q := q) i
  let E := roundTrineDiscAmbientWeakEquiv hq i
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let L := roundTrineAmbientLinear
  let v : X →L[ℝ] C(K, V) := (roundTrineDiscNativeValue hq i).comp G.toContinuousLinearMap
  let w : X →L[ℝ] C(K, T) := (L.symm.toContinuousLinearMap.compLeftContinuous ℝ K).comp v
  have hw (x : X) (z : K) : w x z = L.symm (v x z) := rfl
  have hLw (x : X) (z : K) : L (w x z) = v x z := by rw [hw, L.apply_symm_apply]
  let U : Set X := E ⁻¹' e.source
  let core := U ∩ G ⁻¹' roundDiscNativeSmoothCore (roundTrineNativePlanes i)
  have hc₀ : (0 : X) ∈ (G ⁻¹' roundDiscNativeSmoothCore (roundTrineNativePlanes i)) := by
    change G 0 ∈ roundDiscNativeSmoothCore (roundTrineNativePlanes i)
    rw [G.map_zero]
    exact zero_mem_roundDiscNativeSmoothCore _
  let b (z : ℂ) := triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z))
  let map (x : X) (z : ℂ) := if h : z ∈ K then t (z, v x ⟨z, h⟩) else b z
  have hU : IsOpen U := e.open_source.preimage E.continuous
  have hU₀ : (0 : X) ∈ U := by
    change E 0 ∈ e.source
    rw [E.map_zero]
    exact he₀
  have hc : U ⊆ closure core := by
    have hd := (dense_roundDiscNativeSmoothCore (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i)).preimage
      G.toHomeomorph.isOpenMap
    exact hd.open_subset_closure_inter hU
  have hm (x : X) (z : K) : map x z = t (z, v x z) := by
    unfold map
    rw [dite_eq_left z.property]
  have hv (x : X) (z : K) : v x z = representativeL hq (E x).val z :=
    congrArg (fun u : C(K, V) ↦ u z) (roundTrineDiscNativeValue_eq_weak hq i (G x))
  have hreal (x : X) (hx : x ∈ U) (z : K) :
      v x z ∈ ball (0 : V) r ∧ map x z ∈ ψ.source ∧ ψ (map x z) = representativeL hq (e (E x)).val z := by
    rw [hm, hv]
    exact hGraph (E x) hx z
  have hrawRep (x : X) (ξ : ℂ → T) (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
      (hraw : (x.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ) (z : K) :
      w x z = ξ z := by
    have hG := compactDiscRawSlotMapLp_represented L.toContinuousLinearMap x.val hξ hraw
    have hGV : (G x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [← hGV] at hG
    have h := representativeL_compactDiscWeakL_of_represented (roundTrineNativePlanes i) hq
      (G x) (L ∘ ξ) (L.continuous.comp_continuousOn hξ.continuousOn) hG z
    change v x z = L (ξ z) at h
    rw [hw, h, L.symm_apply_apply]
  have hcore (x : X) (hx : x ∈ core) : ∃ ξ : ℂ → T, ContDiffOn ℝ ∞ ξ closedDisc ∧
      (x.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ := by
    obtain ⟨η, hη, hraw⟩ := hx.2
    have h := compactDiscRawSlotMapLp_represented L.symm.toContinuousLinearMap (G x).val hη hraw
    have hGV : (G x).val = compactDiscRawSlotMapLp L.toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [hGV, compactDiscRawSlotMapLp_symm_left] at h
    exact ⟨L.symm ∘ η, L.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hη, h⟩
  have hW (x : X) (hx : x ∈ U) (z : K) : ‖w x z‖ < r := by
    rw [← norm_roundTrineAmbientLinear, hLw]
    exact mem_ball_zero_iff.1 (hreal x hx z).1
  refine ⟨e, d, r, U, core, map, he₀, he, heC, heD, heFlat, rfl, hU,
    ⟨hU₀, hc₀⟩, inter_subset_left, hc, ?_, ?_, ?_, ?_, hr, hd, hdC, ?_, ?_⟩
  · funext z
    by_cases hz : z ∈ K
    · have h := hreal 0 hU₀ ⟨z, hz⟩
      have hh := h.2.2
      rw [E.map_zero, he] at hh
      change ψ (map 0 z) = representativeL hq (triangleDiscSobolev i) ⟨z, hz⟩ at hh
      rw [representativeL_triangleDiscSobolev] at hh
      exact ψ.injOn h.2.1 (rotatedModel_mem_trineRotatedAffineChart i g z)
        (hh.trans (trineRotatedAffineChart_rotatedModel i g z).symm)
    · exact dite_eq_right hz
  · let tube : (Fin 0 → ℝ) × ℂ × T → TrineProduct := fun x ↦ t (x.2.1, L x.2.2)
    refine ⟨w, tube, r, hr, fun ξ x hξ hraw z ↦ hrawRep x ξ hξ hraw z, hcore, ?_, ?_, ?_⟩
    · have hC : ContDiff ℝ ∞ (fun x : (Fin 0 → ℝ) × ℂ × T ↦ (x.2.1, L x.2.2)) :=
        contDiff_snd.fst.prodMk (L.toContinuousLinearMap.contDiff.comp contDiff_snd.snd)
      apply htC.comp hC.contMDiff.contMDiffOn
      intro x hp
      exact ⟨hp.2.1, mem_ball_zero_iff.2 ((norm_roundTrineAmbientLinear x.2.2).trans_lt hp.2.2)⟩
    · intro x hx z
      refine ⟨hW x hx z, ?_⟩
      change map x z = t (z, L (w x z))
      rw [hm, hLw]
    · intro _ _ z hz u hu v' hv h
      apply L.injective
      apply htInj z hz
      · rwa [mem_ball_zero_iff, norm_roundTrineAmbientLinear, ← mem_ball_zero_iff]
      · rwa [mem_ball_zero_iff, norm_roundTrineAmbientLinear, ← mem_ball_zero_iff]
      · exact h
  · intro x hx
    obtain ⟨η, hη, hraw⟩ := hx.2
    have hη' (z : K) : v x z = η z :=
      representativeL_compactDiscWeakL_of_represented (roundTrineNativePlanes i) hq
        (G x) η hη.continuousOn hraw z
    have hC : ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (fun z : ℂ ↦ t (z, η z)) closedDisc := by
      apply htC.comp (contDiffOn_id.prodMk hη).contMDiffOn
      intro z hz
      refine ⟨hz, ?_⟩
      change η z ∈ ball (0 : V) r
      rw [← show v x ⟨z, hz⟩ = η z from hη' ⟨z, hz⟩]
      exact (hreal x hx.1 ⟨z, hz⟩).1
    exact hC.congr fun z hz ↦ (hm x ⟨z, hz⟩).trans
      (congrArg (fun y : V ↦ t (z, y)) (hη' ⟨z, hz⟩))
  · exact fun x hx z ↦ (hreal x hx z).2
  · exact fun z hz s hs ↦ (htRead z hz s hs).1
  · intro x hx z
    rw [← hv, hm]
    exact ⟨(hreal x hx z).1, (htRead z z.property (v x z) (hreal x hx z).1).2⟩

end JainFirst.NativeInterface.V2
