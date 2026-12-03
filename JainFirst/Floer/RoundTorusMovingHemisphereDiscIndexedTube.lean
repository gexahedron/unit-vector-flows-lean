module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
public import JainFirst.Pairwise.TrineProductReindex
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Tube
import all JainFirst.Pairwise.TrineProductReindex

/-! The genuine indexed lower Clifford tube in one selected moving class,
with the two actual constant equator factors. The exact native raw
coordinate transport has the same radius and state-representation law. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open JainFirst.Pairwise.TrineReindex
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "T" => (F × F × F)
local notation "D" => (Fin 0 → ℝ)
local notation "X" => (Fin 3 → UnitSphere)
local notation "Y" => (UnitSphere × UnitSphere × UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "R₃" => (fun z ↦ Submodule.prod (P z) (R₂ z))
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" R ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) R
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear
local notation "g" => roundTorusMovingHemisphereDiscIndexedTupleEquiv (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap

/-- The state-dependent actual lower map, in the original indexed target. -/
def roundTorusMovingHemisphereDiscIndexedMap (hq : 2 < q) (a : Fin 3 → Circle) (x : U) (z : ℂ) : X :=
  toPi (roundDiscProductMap (m hq (a 0)) (roundDiscProductMap (c hq (a 1)) (c hq (a 2))) (g x) z)

theorem roundTorusMovingHemisphereDiscIndexedMap_apply (hq : 2 < q) (a : Fin 3 → Circle)
    (x : U) (z : ℂ) :
    roundTorusMovingHemisphereDiscIndexedMap hq a x z =
      ![m hq (a 0) (G x).1 z, c hq (a 1) (G x).2.1 z, c hq (a 2) (G x).2.2 z] := by
  unfold roundTorusMovingHemisphereDiscIndexedMap roundTorusMovingHemisphereDiscIndexedDomainEquiv
  rfl

/-- Compatible radii, density and exact fibre properties pass to the
indexed target via its actual regrouping diffeomorphism and the genuine
raw domain linear equivalence. -/
theorem exists_roundTorusMovingHemisphereDiscIndexedTube (hq : 2 < q) (a : Fin 3 → Circle) :
    ∃ U₀ core : Set U, IsOpen U₀ ∧ 0 ∈ core ∧ core ⊆ U₀ ∧ U₀ ⊆ closure core ∧
      (∀ x ∈ U₀, (G x).1 ∈ roundTorusMovingHemisphereDiscNativeRegion hq ∧
        (G x).2.1 ∈ roundDiscEquatorNativeRegion hq ∧ (G x).2.2 ∈ roundDiscEquatorNativeRegion hq) ∧
      (∀ x ∈ core, (G x).1 ∈ roundTorusMovingHemisphereDiscNativeCore hq ∧
        (G x).2.1 ∈ roundDiscEquatorNativeCore hq ∧ (G x).2.2 ∈ roundDiscEquatorNativeCore hq) ∧
      TubularChartRealization (I := Iπ) K μ (q : ℝ≥0∞) jet (ContinuousLinearMap.id ℝ U)
        (W(roundTorusMovingHemisphereDiscIndexedPlanes)).subtypeL (fun _ ↦ (0 : D)) U₀ core
          (roundTorusMovingHemisphereDiscIndexedMap hq a) := by
  obtain ⟨hUm, hm0, hmC, hmD, hm⟩ := roundTorusMovingHemisphereDiscNative_tubularRealization hq (a 0)
  obtain ⟨hUc, hc0, hcC, hcD, hc₁⟩ := roundDiscEquatorNative_tubularRealization hq (a 1)
  have hc₂ := (roundDiscEquatorNative_tubularRealization hq (a 2)).2.2.2.2
  obtain ⟨U₂, C₂, hU₂, h₂0, h₂C, h₂D, h₂U, h₂Gc, h₂⟩ :=
    exists_roundDiscProduct_tubularRealization hUc hUc hc0 hc0 hcC hcC hcD hcD hc₁ hc₂
  obtain ⟨U₃, C₃, hU₃, h₃0, h₃C, h₃D, h₃U, h₃Gc, h₃⟩ :=
    exists_roundDiscProduct_tubularRealization hUm hU₂ hm0 h₂0 hmC h₂C hmD h₂D hm h₂
  obtain ⟨v, t, r, hr, hrepr, hcore, hsmooth, hmap, hinj⟩ := h₃
  let V := (e).symm.toContinuousLinearMap.compLeftContinuous ℝ K |>.comp (v.comp (g).toContinuousLinearMap)
  let u : D × ℂ × E → Y := fun w ↦ t (w.1, w.2.1, e w.2.2)
  let U₀ := g ⁻¹' U₃
  let C₀ := g ⁻¹' C₃
  refine ⟨U₀, C₀, hU₃.preimage (g).continuous, ?_, preimage_mono h₃C, ?_, ?_, ?_,
    V, toPi ∘ u, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · change g 0 ∈ C₃
    rwa [(g).map_zero]
  · intro x hx
    apply (g).toHomeomorph.isOpenMap.preimage_closure_subset_closure_preimage
    exact h₃D hx
  · intro x hx
    have h := h₃U hx
    exact ⟨h.1, (h₂U h.2).1, (h₂U h.2).2⟩
  · intro x hx
    have h := h₃Gc hx
    exact ⟨h.1, (h₂Gc h.2).1, (h₂Gc h.2).2⟩
  · intro ξ x hξ hx z
    have H := compactDiscRawSlotMapLp_represented (e).toContinuousLinearMap x.val hξ hx
    rw [← roundTorusMovingHemisphereDiscIndexedTupleEquiv_val x] at H
    change (e).symm (v (g x) z) = ξ z
    rw [hrepr ((e) ∘ ξ) (g x) ((e).toContinuousLinearMap.contDiff.comp_contDiffOn hξ) H z,
      Function.comp_apply, (e).symm_apply_apply]
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hcore (g x) hx
    have H := compactDiscRawSlotMapLp_represented (e).symm.toContinuousLinearMap (g x).val hξ hraw
    rw [roundTorusMovingHemisphereDiscIndexedTupleEquiv_val, compactDiscRawSlotMapLp_symm_left] at H
    exact ⟨(e).symm ∘ ξ, (e).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, H⟩
  · have hl : ContDiff ℝ ∞ (fun w : D × ℂ × E ↦ (w.1, w.2.1, e w.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((e).toContinuousLinearMap.contDiff.comp contDiff_snd.snd))
    let D₀ : Set (D × ℂ × E) :=
      {w | (∃ x ∈ U₀, (0 : D) = w.1) ∧ w.2.1 ∈ K ∧ ‖w.2.2‖ < r}
    let D₃ : Set (D × ℂ × T) :=
      {w | (∃ x ∈ U₃, (0 : D) = w.1) ∧ w.2.1 ∈ K ∧ ‖w.2.2‖ < r}
    have hL : MapsTo (fun w : D × ℂ × E ↦ (w.1, w.2.1, e w.2.2)) D₀ D₃ := by
      rintro w ⟨⟨x, hx, hp⟩, hz, hv⟩
      exact ⟨⟨g x, hx, hp⟩, hz, by simpa only [roundTorusMovingHemisphereDiscIndexedLinear_norm] using hv⟩
    have ht : ContMDiffOn 𝓘(ℝ, D × ℂ × E) I₃ ∞ u D₀ :=
      hsmooth.comp hl.contMDiff.contMDiffOn hL
    exact contMDiff_toPi.comp_contMDiffOn ht
  · intro x hx z
    obtain ⟨hv, hm⟩ := hmap (g x) hx z
    change ‖(e).symm (v (g x) z)‖ < r ∧
      toPi (roundDiscProductMap (m hq (a 0)) (roundDiscProductMap (c hq (a 1)) (c hq (a 2))) (g x) z) =
        toPi (t (0, z, e ((e).symm (v (g x) z))))
    rw [(e).apply_symm_apply, hm]
    rw [← roundTorusMovingHemisphereDiscIndexedLinear_norm ((e).symm (v (g x) z)), (e).apply_symm_apply]
    exact ⟨hv, rfl⟩
  · intro x hx z hz v₁ hv₁ v₂ hv₂ he
    apply (e).injective
    apply hinj (g x) hx z hz
    · exact mem_ball_zero_iff.2 (by rw [roundTorusMovingHemisphereDiscIndexedLinear_norm]; exact mem_ball_zero_iff.1 hv₁)
    · exact mem_ball_zero_iff.2 (by rw [roundTorusMovingHemisphereDiscIndexedLinear_norm]; exact mem_ball_zero_iff.1 hv₂)
    · exact coordinateDiffeomorph.symm.injective he

end JainFirst.NativeInterface.V2
