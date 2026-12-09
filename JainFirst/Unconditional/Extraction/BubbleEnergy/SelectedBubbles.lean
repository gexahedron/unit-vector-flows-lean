module

public import JainFirst.Native.BlockC2SphereDegree
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedLabels
public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartTransfer
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.StripBubbleEnergy
import all JainFirst.Native.BlockC2SphereDegree
import all JainFirst.J0TriangleSphereArea
import all JainFirst.SphereProductMaslovSections
import all JainFirst.Floer.Cards.UniformDiscEnergyGap
import all JainFirst.NativeInterface.Coherence
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A common energy cost for actual selected sphere and disc bubbles

The round product area of every smooth sphere is in `4π ℤ`, independently of its
almost complex structure. Positivity for a nonconstant tame sphere therefore gives
the same `4π` lower bound for every frozen structure of every selected polygon.
The four literal boundary labels carry the fixed product structure; their compact
embedded Lagrangian presentations give one positive disc cost. Its finite minimum
is independent of the seed, arity, domain and node.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.Extraction.BubbleEnergy

open Floer Floer.V4 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

section SphereProduct

variable {D : Type} [Fintype D]
    {Q : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)}

/-- Every actual sphere in any finite round product has area in `4π ℤ`.
Its structure is arbitrary: the proof uses only the smooth sphere map. -/
theorem sphereProduct_sphere_area_mem_four_pi (u : HolomorphicSphere Q) :
    ∃ n : ℤ, u.area (sphereProductForm D) = (4 * Real.pi) * (n : ℝ) := by
  classical
  let f (i : D) : C(OnePoint ℂ, OnePoint ℂ) :=
    ⟨fun z ↦ OnePoint.homeomorphSphere.symm (u.val z i),
      OnePoint.homeomorphSphere.symm.continuous.comp
        ((continuous_apply i).comp u.property.1.continuous)⟩
  have hf (i : D) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i) := by
    simpa only [f, ContinuousMap.coe_mk, Function.comp_def, roundRiemannSphere_symm_apply] using
      (roundRiemannSphere.symm.contMDiff.of_le (by simp)).comp
        ((contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2) (i := i)).comp u.property.1)
  let φ (i : D) : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
    SmoothForm.mpullback (fun z ↦ u.val z i)
      ((contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2)).comp u.property.1) sphereAreaForm
  have hφ (i : D) : φ i = SmoothForm.mpullback (f i) (hf i)
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm) := by
    have heq : (sphereDiffeomorph : OnePoint ℂ → UnitSphere) ∘ f i =
        fun z ↦ u.val z i := by
      funext z
      change roundRiemannSphere (OnePoint.homeomorphSphere.symm (u.val z i)) = _
      rw [roundRiemannSphere_apply, Homeomorph.apply_symm_apply]
    have h := SmoothForm.mpullback_mpullback (f i) sphereDiffeomorph
      (hf i) sphereDiffeomorph.contMDiff sphereAreaForm
    rw [sphereDiffeomorph_pullback] at h
    simpa only [heq, φ, sphereForm] using h.symm
  have hi (i : D) : integralTopForm riemannSphereOrientation (φ i).val =
      (4 * Real.pi) * (riemannSphere_degree (f i) : ℝ) := by
    rw [hφ, SmoothForm.coe_mpullback, SmoothForm.smul_toRoughForm]
    exact riemannSphere_integral_eq_four_pi_mul_degree (f i) (hf i)
  have hsum : SmoothForm.mpullback u.val u.property.1 (sphereProductForm D) = ∑ i, φ i := by
    rw [sphereProductForm, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [SmoothForm.mpullback_mpullback]
    rfl
  have hsumIntegral (s : Finset D) :
      integralTopForm riemannSphereOrientation (∑ i ∈ s, φ i).val =
        ∑ i ∈ s, integralTopForm riemannSphereOrientation (φ i).val := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integralTopForm_zero _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothForm.add_toRoughForm,
        integralTopForm_add_of_compactSpace riemannSphereOrientation
          ((φ i).isSmoothForm.of_le (by simp))
          ((∑ j ∈ s, φ j).isSmoothForm.of_le (by simp)), ih]
  have harea : u.area (sphereProductForm D) = integralTopForm riemannSphereOrientation
      (SmoothForm.mpullback u.val u.property.1 (sphereProductForm D)).val := by
    rw [HolomorphicSphere.area, SmoothForm.coe_mpullback]
    exact (SphereAreaComparison.integral_eq_affine_area
      (sphereProductForm D) u.property.1).symm
  refine ⟨∑ i, riemannSphere_degree (f i), ?_⟩
  rw [harea, hsum, hsumIntegral]
  simp only [hi, Int.cast_sum, Finset.mul_sum]

/-- Every nonconstant sphere for any tame structure on the round product has positive area. -/
theorem sphereProduct_sphere_area_pos (hQ : (sphereProductForm D).Tames Q)
    (u : HolomorphicSphere Q) (hu : ∃ x y, u.val x ≠ u.val y) :
    0 < u.area (sphereProductForm D) := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_sphere_area_gap hQ
  apply hε.trans_le
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  apply hgap u.property.1.continuous ((u.property.1.of_le (by simp)).comp hc)
    u.property.2 (StripCompactness.integrable_sphere_areaDensity u)
  rintro ⟨p, hp⟩
  obtain ⟨x, y, hxy⟩ := hu
  exact hxy ((hp x).trans (hp y).symm)

/-- The actual sphere threshold is uniform over the entire space of tame structures. -/
theorem sphereProduct_four_pi_le_sphere_area (hQ : (sphereProductForm D).Tames Q)
    (u : HolomorphicSphere Q) (hu : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area (sphereProductForm D) := by
  obtain ⟨n, hn⟩ := sphereProduct_sphere_area_mem_four_pi u
  have hpos := sphereProduct_sphere_area_pos hQ u hu
  rw [hn] at hpos ⊢
  have hnpos : 0 < n := by
    have h : 0 < (n : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR
    (by positivity : (0 : ℝ) ≤ 4 * Real.pi)

end SphereProduct

section Selected

open SmallEnergy

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "Fₛ" => sphereProductForm Dt
local notation "J₀" => potentialProductStructure Dt
local notation "Label" => Option V2.Label
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "L" => V2.decoratedLabels G

include φ

private theorem exists_pos_selected_label_disc_gap (X : Label) :
    ∃ ε > 0, ∀ u : HolomorphicDisc Iₛ (L X) J₀,
      u.val.Nonconstant → ε ≤ u.val.area Fₛ := by
  let B := NativeInterface.V2.graphBranes G φ (V2.decoration X)
  let : CompactSpace B.carrier := selectedBrane_compactSpace G φ X
  let : B.model.Boundaryless := selectedBrane_boundaryless G φ X
  let : IsManifold B.model ∞ B.carrier := selectedBrane_isManifold G φ X
  obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap
    (Native.Slice.Block.productStructure_compatible Dt).tames
    (selectedBrane_isLagrangianEmbedding G φ X)
  rw [selectedBrane_range G φ X] at hgap
  exact ⟨ε, hε, fun u hu ↦ u.le_area_of_gap hgap hu⟩

/-- One positive cost works for every actual nonconstant disc on all four selected labels. -/
theorem exists_pos_selected_disc_area_gap :
    ∃ δ > 0, ∀ (X : Label) (u : HolomorphicDisc Iₛ (L X) J₀),
      u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  classical
  choose ε hε hgap using exists_pos_selected_label_disc_gap G φ
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finset (Finset.univ : Finset Label) ε
    (fun X _ ↦ hε X)
  exact ⟨δ, hδ, fun X u hu ↦ (hδle X (Finset.mem_univ _)).trans (hgap X u hu)⟩

/-- A seed-independent threshold for actual spheres with arbitrary tame frozen structures
and actual discs on every selected boundary label. -/
theorem exists_pos_selected_bubble_area_gap :
    ∃ δ > 0,
      (∀ (Q : SmoothAlmostComplexStructure Iₛ Mₛ), (Fₛ).Tames Q →
        ∀ u : HolomorphicSphere Q, (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area Fₛ) ∧
      ∀ (X : Label) (u : HolomorphicDisc Iₛ (L X) J₀),
        u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  obtain ⟨ε, hε, hd⟩ := exists_pos_selected_disc_area_gap G φ
  refine ⟨min (4 * Real.pi) ε, lt_min (by positivity) hε, ?_, ?_⟩
  · intro Q hQ u hu
    exact (min_le_left _ _).trans (sphereProduct_four_pi_le_sphere_area hQ u hu)
  · intro X u hu
    exact (min_le_right _ _).trans (hd X u hu)

/-- The common threshold applies at every actual source point of every selected polygon,
with tameness derived from that polygon's own compatibility field. -/
theorem exists_pos_selected_polygon_bubble_area_gap :
    ∃ δ > 0, ∀ (a : Λ) (n : ℕ) (X : Fin (n + 1) → Label) (d : PolygonDomain n),
      (∀ (z : ℂ) (_hz : z ∈ d.surface)
        (u : HolomorphicSphere (((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure z)),
        (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area Fₛ) ∧
      ∀ (lab : Label) (u : HolomorphicDisc Iₛ (L lab) J₀),
        u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  obtain ⟨δ, hδ, hs, hd⟩ := exists_pos_selected_bubble_area_gap G φ
  refine ⟨δ, hδ, fun a n X d ↦ ⟨?_, hd⟩⟩
  intro z hz u hu
  exact hs _ (((Polygon.selectedGeometry G φ a).polygonData n X d).compatible z hz).tames u hu

/-- At every actual selected side point, including nullary domains, the frozen
structure is exactly the product structure supplied by native coherence. -/
theorem selected_boundary_node_structure_eq (a : Λ) (n : ℕ)
    (X : Fin (n + 1) → Label) (d : PolygonDomain n) (i : Fin (n + 1)) (z : d.side i) :
    (((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure z.val) = J₀ :=
  (Polygon.selectedGeometry_nativeCoherent G φ a).2.2.1.2.2 n X d i z.val z.property

/-- At an actual selected boundary-side point, the attached disc uses the actual
frozen structure. The threshold is chosen before all source data in every arity. -/
theorem exists_pos_selected_boundary_node_disc_area_gap :
    ∃ δ > 0, ∀ (a : Λ) (n : ℕ) (X : Fin (n + 1) → Label) (d : PolygonDomain n)
      (i : Fin (n + 1)) (z : d.side i)
      (u : HolomorphicDisc Iₛ (L (FloerGeometry.sideLabels X i))
        (((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure z.val)),
      u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_selected_disc_area_gap G φ
  refine ⟨δ, hδ, fun a n X d i z ↦ ?_⟩
  rw [selected_boundary_node_structure_eq G φ a n X d i z]
  exact hd (FloerGeometry.sideLabels X i)

/-- One common cost controls actual interior sphere nodes and actual labelled boundary
disc nodes of every selected polygon, uniformly before the seed, arity, domain and node. -/
theorem exists_pos_selected_node_bubble_area_gap :
    ∃ δ > 0, ∀ (a : Λ) (n : ℕ) (X : Fin (n + 1) → Label) (d : PolygonDomain n),
      (∀ (z : ℂ) (_hz : z ∈ d.surface)
        (u : HolomorphicSphere
          (((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure z)),
        (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area Fₛ) ∧
      ∀ (i : Fin (n + 1)) (z : d.side i)
        (u : HolomorphicDisc Iₛ (L (FloerGeometry.sideLabels X i))
          (((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure z.val)),
        u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  obtain ⟨ε, hε, hs, hd⟩ := exists_pos_selected_bubble_area_gap G φ
  refine ⟨ε, hε, fun a n X d ↦ ⟨?_, ?_⟩⟩
  · intro z hz u hu
    exact hs _ (((Polygon.selectedGeometry G φ a).polygonData n X d).compatible z hz).tames u hu
  · intro i z
    rw [selected_boundary_node_structure_eq G φ a n X d i z]
    exact hd (FloerGeometry.sideLabels X i)

/-- The same cost applies to the actual selected strip's time-frozen spheres and to
actual discs with its two endpoint-frozen structures, before every seed and label pair. -/
theorem exists_pos_selected_strip_bubble_area_gap :
    ∃ δ > 0, ∀ (a : Λ) (X Y : Label),
      (∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ∀ u : HolomorphicSphere
          (((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth t),
        (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area Fₛ) ∧
      (∀ u : HolomorphicDisc Iₛ (L X)
        (((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth 0),
        u.val.Nonconstant → δ ≤ u.val.area Fₛ) ∧
      ∀ u : HolomorphicDisc Iₛ (L Y)
        (((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth 1),
        u.val.Nonconstant → δ ≤ u.val.area Fₛ := by
  obtain ⟨δ, hδ, hs, hd⟩ := exists_pos_selected_bubble_area_gap G φ
  refine ⟨δ, hδ, fun a X Y ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t _ u hu
    apply hs _ ?_ u hu
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < (Fₛ).eval₂ x v
      ((((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth t).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism] using
      ((Polygon.selectedGeometry G φ a).pairData X Y).tame t x v hv
  · have hJ : (((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth 0) = J₀ := by
      rw [Polygon.selectedGeometry_pairData]
      exact Polygon.selectedPair_freezeSmooth_ends G φ X Y 0 (Or.inl rfl)
    rw [hJ]
    exact hd X
  · have hJ : (((Polygon.selectedGeometry G φ a).pairData X Y).complexStructure.freezeSmooth 1) = J₀ := by
      rw [Polygon.selectedGeometry_pairData]
      exact Polygon.selectedPair_freezeSmooth_ends G φ X Y 1 (Or.inr rfl)
    rw [hJ]
    exact hd Y

end Selected

end JainFirst.Unconditional.Extraction.BubbleEnergy
