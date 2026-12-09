module

public import JainFirst.Floer.V5.Native.Compactness2Curvature
public import JainFirst.Floer.V5.Native.CompactnessPrisms
import all JainFirst.Floer.V5.Native.CompactnessEnergy
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5.Counts
import all JainFirst.RelativeEvaluation

/-!
# Curvature loss and class-preserving native component limits

Curvature on shrinking source sets tends to zero uniformly over all maps. On a
fixed actual marked domain, convergence off a finite set and an actual labelled
prism imply class preservation and conservation of geometric energy, including
the principal perturbed component and all unperturbed bubbles.

The energy identities and curvature convergence are proved, rather than assumed.
The displayed area/class comparisons, bubble normalizations, and geometric
prisms remain explicit. Varying-domain stable extraction is not asserted.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function HomologicalComplex
open HomologicalComplex.homotopyCofiber MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))

local notation "inclₜ" =>
  labelledInclusion (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)

/-- Shrinking source sets have vanishing signed and absolute curvature integrals,
uniformly over arbitrary maps. Thus a fixed native K contributes no bubble curvature. -/
theorem component_curvature_small_sets (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (u : ℕ → ℂ → Dart E → UnitSphere) (S : ℕ → Set ℂ)
    (hS : ∀ k, S k ⊆ openDisc)
    (hvol : Tendsto (fun k ↦ volume.real (S k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z in S k, hamiltonianCurvature K n X d z (u k z)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ z in S k, |hamiltonianCurvature K n X d z (u k z)|) atTop (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := exists_component_curvature_bound D K h X d
  have hfinite k : volume (S k) < ⊤ :=
    (measure_mono (hS k)).trans_lt isBounded_ball.measure_lt_top
  have hlim : Tendsto (fun k ↦ B * volume.real (S k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvol.const_mul B
  constructor
  · apply squeeze_zero_norm _ hlim
    intro k
    exact norm_setIntegral_le_of_norm_le_const (hfinite k) fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z (hS k hz) (u k z)
  · apply squeeze_zero_norm _ hlim
    intro k
    exact norm_setIntegral_le_of_norm_le_const (hfinite k) fun z hz ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hB z (hS k hz) (u k z)

/-- A finite-set component limit and actual labelled prisms conserve the class
and geometric energy. The source and principal energy identities and the signed
curvature convergence are conclusions of existing analytic theorems.
Area/class comparison and prism construction remain explicit geometric inputs. -/
theorem component_energy_conservation_of_prisms_off_finset
    (h : InteriorSupported D K) {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℕ → ℂ → Dart E → UnitSphere} {v : ℂ → Dart E → UnitSphere}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ (u k) d.surface)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ v d.surface)
    (hEu : ∀ k, IntegrableOn ((polygonData D K n X d).energyDensity (u k)) openDisc)
    (hEv : IntegrableOn ((polygonData D K n X d).energyDensity v) openDisc)
    (Z : Finset ℂ)
    (hlim : ∀ z ∈ openDisc, z ∉ Z → Tendsto (fun k ↦ u k z) atTop (𝓝 (v z)))
    {ι : Type} [Fintype ι]
    (area : HybridClass (G := G) (g := g) →+ ℝ)
    (c : ℕ → (Cₛ (TopCat.of (Dart E → UnitSphere))).X 2)
    (l : ℕ → (labelledChains (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 1)
    (c₀ : (Cₛ (TopCat.of (Dart E → UnitSphere))).X 2)
    (l₀ : (labelledChains (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 1)
    (a : ι → (Cₛ (TopCat.of (Dart E → UnitSphere))).X 2)
    (b : ι → (labelledChains (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 1)
    (bubbleEnergy : ι → ℝ)
    (harea : ∀ k, (∫ z in openDisc, areaDensity (u k) z) =
      area (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) (c k) (l k)))
    (harea₀ : (∫ z in openDisc, areaDensity v z) =
      area (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) c₀ l₀))
    (hbubble : ∀ i, bubbleEnergy i =
      area (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) (a i) (b i)))
    (hprism : ∀ᶠ k in atTop, ∃ W :
      (polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 3,
      inrX inclₜ 2 (c k) -
        inlX inclₜ 1 2 (rfl : (ComplexShape.down ℕ).Rel 2 1) (l k) -
        ((inrX inclₜ 2 c₀ - inlX inclₜ 1 2 (rfl : (ComplexShape.down ℕ).Rel 2 1) l₀) +
          ∑ i, (inrX inclₜ 2 (a i) -
            inlX inclₜ 1 2 (rfl : (ComplexShape.down ℕ).Rel 2 1) (b i))) =
        (polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).d 3 2 W) :
    (∀ᶠ k in atTop, PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
      (decoratedLabels G g) (c k) (l k) =
      PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) c₀ l₀ +
        ∑ i, PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
          (decoratedLabels G g) (a i) (b i)) ∧
    Tendsto (fun k ↦ ∫ z in openDisc, (polygonData D K n X d).energyDensity (u k) z) atTop
      (𝓝 ((∫ z in openDisc, (polygonData D K n X d).energyDensity v z) +
        ∑ i, bubbleEnergy i)) := by
  obtain ⟨C, hC, hCsub, hK⟩ :=
    component_compactSupport_of_interiorSupported D K h n X d
  have hsource k := component_energy_eq_area_sub_curvature D K X d
    (hu k) hC hCsub hK (hEu k)
  have hprincipal := component_energy_eq_area_sub_curvature D K X d
    hv hC hCsub hK hEv
  rw [harea₀] at hprincipal
  have hR := (component_curvature_integrals_tendsto_off_finset D K h X d
    (fun k ↦ (hu k).continuousOn.mono (openDisc_subset_surface d)) Z hlim).1
  let a' : Option ι → (Cₛ (TopCat.of (Dart E → UnitSphere))).X 2 := fun i ↦ i.elim c₀ a
  let b' : Option ι →
      (labelledChains (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 1 :=
    fun i ↦ i.elim l₀ b
  let e' : Option ι → ℝ := fun i ↦ i.elim
    (∫ z in openDisc, (polygonData D K n X d).energyDensity v z) bubbleEnergy
  let R' : Option ι → ℝ := fun i ↦ i.elim
    (∫ z in openDisc, hamiltonianCurvature K n X d z (v z)) (fun _ ↦ 0)
  have hcomponents : ∀ i, e' i =
      area (PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) (a' i) (b' i)) - R' i := by
    intro i
    cases i with
    | none => exact hprincipal
    | some i => simpa only [e', a', b', R', Option.elim_some, sub_zero] using hbubble i
  have hprism' : ∀ᶠ k in atTop, ∃ W :
      (polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).X 3,
      inrX inclₜ 2 (c k) -
        inlX inclₜ 1 2 (rfl : (ComplexShape.down ℕ).Rel 2 1) (l k) -
        ∑ i, (inrX inclₜ 2 (a' i) -
          inlX inclₜ 1 2 (rfl : (ComplexShape.down ℕ).Rel 2 1) (b' i)) =
        (polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).d 3 2 W := by
    simpa only [Fintype.sum_option, a', b', Option.elim_none, Option.elim_some] using hprism
  have hR' : Tendsto (fun k ↦ ∫ z in openDisc, hamiltonianCurvature K n X d z (u k z))
      atTop (𝓝 (∑ i, R' i)) := by
    simpa only [Fintype.sum_option, R', Option.elim_none, Option.elim_some,
      Finset.sum_const_zero, add_zero] using hR
  have hconserve := energy_conservation_of_curvature_prisms
    (X := TopCat.of (Dart E → UnitSphere)) area
    (energy := fun k ↦ ∫ z in openDisc, (polygonData D K n X d).energyDensity (u k) z)
    (curvature := fun k ↦ ∫ z in openDisc, hamiltonianCurvature K n X d z (u k z))
    (componentEnergy := e') (componentCurvature := R')
    (fun k ↦ by simpa only [harea k] using hsource k)
    hcomponents hprism' hR'
  simpa only [Fintype.sum_option, a', b', e', Option.elim_none, Option.elim_some] using hconserve

end JainFirst.Floer.V5_1.NativeCompactness
