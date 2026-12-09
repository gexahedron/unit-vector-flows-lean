module

public import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.NativeStripBoundaryFilling
import all JainFirst.HomogeneousStripClosedLimit
import all JainFirst.StripBubble3Boundary
import all JainFirst.StableExtractionReparametrize
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! # Filling an actual isolated puncture on either closed strip edge -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

private theorem closedEdgeFilling_lower : boundaryAffine false 0 1 = id := by
  funext z
  simp [boundaryAffine]

private theorem closedEdgeFilling_upper :
    boundaryAffine true 0 1 = fun z : ℂ ↦ Complex.I - z := by
  funext z
  simp [boundaryAffine]

private theorem closedEdgeFilling_isometry (upper : Bool) :
    Isometry (boundaryAffine upper 0 1) := by
  cases upper
  · exact closedEdgeFilling_lower.symm ▸ isometry_id
  · rw [closedEdgeFilling_upper]
    apply Isometry.of_dist_eq
    intro x y
    have h : Complex.I - x - (Complex.I - y) = y - x := by abel
    change dist (Complex.I - x) (Complex.I - y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, h, norm_sub_rev]

private theorem closedEdgeFilling_measurePreserving (upper : Bool) :
    MeasurePreserving (boundaryAffine upper 0 1) (volume : Measure ℂ) volume := by
  cases upper
  · rw [closedEdgeFilling_lower]
    exact MeasurePreserving.id volume
  · rw [closedEdgeFilling_upper]
    exact (volume : Measure ℂ).measurePreserving_sub_left Complex.I

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} {D : StripData form} {j : N → M}

/-- An isolated point on the actual lower or upper strip boundary has a
smooth filling on the original closed strip. The value at the filled point
lies on the given labelled brane. -/
theorem exists_nativeStrip_closedEdge_filling
    (hω : form.IsSymplectic) (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (Z : Finset ℂ) {v : ℂ → M} {p : ℂ} (upper : Bool)
    (hp : p.im = if upper then 1 else 0)
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (hCR : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)))
    (htrace : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      z.im = (if upper then 1 else 0) → v z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form v (complexStrip \ (Z : Set ℂ)))
      (complexStrip \ (Z : Set ℂ))) :
    ∃ q ∈ range j, ∃ r > 0,
      ContMDiffOn Iℂ I ∞ (Function.update v p q) (complexStrip ∩ ball p r) := by
  let S := complexStrip \ (Z : Set ℂ)
  let g := boundaryAffine upper 0 1
  let x := g p
  have hgi : Involutive g := closedLimit_edge_involutive upper
  have hg := closedLimit_edge_contDiff upper
  have hgI : Isometry g := closedEdgeFilling_isometry upper
  have hx : x.im = 0 := by
    change (boundaryAffine upper 0 1 p).im = 0
    rw [closedLimit_edge_im, hp]
    cases upper <;> simp
  let G : ℂ ≃ₜ ℂ :=
    { toEquiv := { toFun := g, invFun := g, left_inv := hgi, right_inv := hgi }
      continuous_toFun := hg.continuous
      continuous_invFun := hg.continuous }
  let T := g ⁻¹' (Z.erase p : Set ℂ)ᶜ ∩ {z : ℂ | z.im < 1 / 2}
  have hT : IsOpen T := ((Z.erase p).finite_toSet.isClosed.isOpen_compl.preimage
    hg.continuous).inter (isOpen_lt continuous_im continuous_const)
  have hxin : x ∈ T := ⟨by change g (g p) ∉ Z.erase p; rw [hgi p]; simp,
    by change x.im < 1 / 2; rw [hx]; norm_num⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hT x hxin
  let B := ball x R \ {x}
  let W := HP ∩ B
  have hB : IsOpen B := isOpen_ball.sdiff isClosed_singleton
  have hWm : MeasurableSet W := (isClosed_le continuous_const continuous_im).measurableSet.inter
    hB.measurableSet
  let a : ℝ := if upper then 1 else 0
  let b : ℝ := if upper then -1 else 1
  have htime (z : ℂ) : (g z).im = a + b * z.im := by
    rw [closedLimit_edge_im]
    cases upper <;> simp [a, b, sub_eq_add_neg]
  have hm : MapsTo g W S := by
    intro z hz
    have htz : z ∈ T := hRsub hz.2.1
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := htz.2
    refine ⟨?_, ?_⟩
    · change (g z).im ∈ Icc (0 : ℝ) 1
      rw [closedLimit_edge_im]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
    · intro hgZ
      have hneq : g z ≠ p := fun h ↦ hz.2.2 (hgi.injective (h.trans (hgi p).symm))
      exact htz.1 (Finset.mem_erase.2 ⟨hneq, hgZ⟩)
  have huniq : UniqueDiffOn ℝ W := (uniqueDiffOn_setOfPred_le_im 0).inter hB
  have hdb (z : ℂ) := (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
  have hmd (z : ℂ) (hz : z ∈ W) := hv.mdifferentiableOn (by simp) _ (hm hz)
  have hd (z : ℂ) (hz : z ∈ W) :
      mfderivWithin Iℂ I (v ∘ g) W z = mfderivWithin Iℂ I (v ∘ g) HP z :=
    mfderivWithin_inter (hB.mem_nhds hz.2)
  have hCR' (z : ℂ) (hz : z ∈ W) : mfderivWithin Iℂ I (v ∘ g) HP z Complex.I =
      D.complexStructure.freezeSmooth (a + b * z.im) ((v ∘ g) z)
        (mfderivWithin Iℂ I (v ∘ g) HP z (1 : ℂ)) := by
    have h := StableExtraction.cauchyRiemann_comp_complex (huniq z hz) hm (hdb z)
      (hmd z hz) (hCR _ (hm hz))
    rwa [hd z hz, htime] at h
  have hmass : IntegrableOn (boundaryAreaDensity form (v ∘ g) HP) (HP ∩ ball x R) := by
    have hc : IntegrableOn ((boundaryAreaDensity form v S) ∘ g) W :=
      (((closedEdgeFilling_measurePreserving upper).integrableOn_image G.measurableEmbedding).1
        (harea.mono_set (image_subset_iff.2 hm)))
    have hc' : IntegrableOn (boundaryAreaDensity form (v ∘ g) HP) W := by
      apply hc.congr_fun _ hWm
      intro z hz
      have h := StableExtraction.boundaryAreaDensity_comp_complex form (huniq z hz) hm
        (hdb z) (hmd z hz)
      rw [boundaryAreaDensity, hd z hz, (hasDerivAt_boundaryAffine upper 0 1 z).deriv] at h
      cases upper <;> simpa [boundaryAreaDensity, Function.comp_def] using h.symm
    apply hc'.congr_set_ae
    have hnull : ∀ᵐ z : ℂ ∂volume, z ≠ x := ae_iff.2 (by simp)
    filter_upwards [hnull] with z hz
    simp [W, B, hz]
  have hv' : ContMDiffOn Iℂ I 3 (v ∘ g) W :=
    (hv.comp hg.contMDiff.contMDiffOn hm).of_le (by simp)
  have htrace' (z : ℂ) (hz : z ∈ B) (hz₀ : z.im = 0) : (v ∘ g) z ∈ range j := by
    have hw : z ∈ W := ⟨by change 0 ≤ z.im; rw [hz₀], hz⟩
    apply htrace (g z) (hm hw)
    rw [htime, hz₀, mul_zero, add_zero]
  obtain ⟨q, hq, _, r, hr, hw, _⟩ :=
    exists_nativeStripTime_boundary_filling D hω hL a b hx hR hv' hCR' htrace' hmass
  refine ⟨q, hq, r, hr.1, ?_⟩
  have hback : MapsTo g (complexStrip ∩ ball p r) (HP ∩ ball x r) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hz' : z.im ∈ Icc (0 : ℝ) 1 := hz.1
      change 0 ≤ (g z).im
      rw [closedLimit_edge_im]
      cases upper
      · exact hz'.1
      · exact sub_nonneg.2 hz'.2
    · change dist (g z) (g p) < r
      rw [hgI.dist_eq]
      exact hz.2
  have hsm := hw.comp hg.contMDiff.contMDiffOn hback
  have heq : (Function.update (v ∘ g) x q) ∘ g = Function.update v p q := by
    funext z
    by_cases hz : z = p
    · subst z
      simp [x]
    have hgz : g z ≠ x := fun h ↦ hz (hgi.injective h)
    simp [Function.comp_def, Function.update_of_ne hz, Function.update_of_ne hgz, hgi z]
  rwa [heq] at hsm

end JainFirst.Floer
