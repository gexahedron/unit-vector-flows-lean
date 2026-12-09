module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps
public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
public import JainFirst.Pairwise.SpatialStripTubeOpenRange
import all JainFirst.Floer.StripCore

/-! The reference strip equation on a whole incoming plateau, not
just on the fixed fibre of its central solution. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped Topology Manifold ContDiff ENNReal

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N]

local notation "AmbientM" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "C" => (Pair × N)
local notation "IC" => ModelWithCorners.prod Iₚ I

variable [IsManifold I ∞ N]

/-- On an open set where the reference datum is genuinely split,
nearby maps with arbitrary planar coordinate have the literal planar
and compact residuals, without assuming that they solve either equation. -/
theorem plateau_residual_components
    {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN))
    (B : StripData (compactForm formN))
    (hA : ∀ t x, A.hamiltonian (t,x) = 0)
    (hB : ∀ t x, B.hamiltonian (t,x) = 0)
    {U : Set ℂ}
    (hJ : ∀ (t : ℝ) (x : AmbientM), x.1.1 ∈ U →
      ∀ v : TangentSpace IM x,
      A.complexStructure.tangentEndomorphism (t,x) v =
        ((Complex.I * v.1.1,
          (B.complexStructure.tangentEndomorphism (t,compactProjection x) (v.1.2,v.2)).1),
          (B.complexStructure.tangentEndomorphism (t,compactProjection x) (v.1.2,v.2)).2))
    {f : C(Square, AmbientM)} (hf : ContMDiffOn IP IM ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (hU : (stripMap f z).1.1 ∈ U) :
    mfderiv IP IM (stripMap f) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap f z)
        (stripTimeDerivative A f z) =
      let s := mfderiv IP IM (stripMap f) z (1, 0)
      let t := mfderiv IP IM (stripMap f) z (0, 1)
      let r := mfderiv IP IC (stripMap (projectMap f)) z (1, 0) +
        B.complexStructure.tangentEndomorphism (z.2, stripMap (projectMap f) z)
          (stripTimeDerivative B (projectMap f) z)
      ((s.1.1 + Complex.I * t.1.1, r.1), r.2) := by
  simp only [stripTimeDerivative, funext (hA z.2), funext (hB z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  rw [hJ z.2 (stripMap f z) hU, projectMap_derivative hf hz, projectMap_derivative hf hz]
  rfl

section NativeEnd

open NativeCylindricalEdgeFirst

variable (D : Type) [Fintype D]
local notation "Iᵣ" => (JainFirst.Floer.sphereProductModel D)
local notation "Iₖ" => (ModelWithCorners.prod Iₚ Iᵣ)
local notation "Iedge" => (ModelWithCorners.prod Iₜ Iᵣ)
local notation "Rest" => (D → UnitSphere)
local notation "Edge" => (CobordismFixedBoundaryAmbient (D → UnitSphere))

variable {J₀ : SmoothAlmostComplexStructure
    (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
      (JainFirst.Floer.sphereProductModel D))
    ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  (h₀ : (NativeCylindricalEdgeFirst.compactForm D).Compatible J₀)
  (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm D))

/-- The actual edge-first reference data have the product residual for
every smooth map taking the test point into the same end plateau. -/
theorem nativeEnd_plateau_residual_components {c : ℝ} (hc : 0 < c) (k : Fin 3)
    (hZero : ∀ t x, (Q k).hamiltonian (t,x) = 0)
    {f : C(Square, Edge)} (hf : ContMDiffOn IP Iedge ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hU : (stripMap f z).1.1 ∈ nativeCylindricalEndNeighborhood c k) :
    mfderiv IP Iedge (stripMap f) z (1, 0) +
      (data D h₀ Q c).complexStructure.tangentEndomorphism (z.2, stripMap f z)
        (stripTimeDerivative (data D h₀ Q c) f z) =
      let s := mfderiv IP Iedge (stripMap f) z (1, 0)
      let t := mfderiv IP Iedge (stripMap f) z (0, 1)
      let r := mfderiv IP Iₖ (stripMap (projectMap f)) z (1, 0) +
        (Q k).complexStructure.tangentEndomorphism (z.2, stripMap (projectMap f) z)
          (stripTimeDerivative (Q k) (projectMap f) z)
      ((s.1.1 + Complex.I * t.1.1, r.1), r.2) := by
  apply plateau_residual_components (data D h₀ Q c) (Q k) (fun _ _ ↦ rfl) hZero
    (U := nativeCylindricalEndNeighborhood c k) _ hf hz hU
  rintro t ⟨⟨p,x⟩,y⟩ hp v
  exact data_at_end D h₀ Q hc k t hp (x,y) v

open NativeInterface.V2

local instance plateauFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A single open state neighborhood in the original weighted tube
stays over the end plateau, hence all of its dense smooth core has
the same physical split residual. -/
theorem exists_nativeEnd_plateau_split_on_nearbyCore
    {c δ : ℝ} (hc : 0 < c) (k : Fin 3)
    (hZero : ∀ t x, (Q k).hamiltonian (t,x) = 0)
    {planes : Bool → ℝ → Submodule ℝ
      ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
    (T : SpatialStripTube Iedge (M := Edge) δ planes)
    (hCentre : ∀ q, (T.map 0 q).1.1 ∈ nativeCylindricalEndNeighborhood c k) :
    ∃ ε > (0 : ℝ), ∀ b ∈ T.core, ‖T.fullBoundedValue b‖ < ε →
      ∀ z ∈ openStrip,
        mfderiv IP Iedge (stripMap (T.map b)) z (1, 0) +
          (data D h₀ Q c).complexStructure.tangentEndomorphism (z.2, stripMap (T.map b) z)
            (stripTimeDerivative (data D h₀ Q c) (T.map b) z) =
          let s := mfderiv IP Iedge (stripMap (T.map b)) z (1, 0)
          let t := mfderiv IP Iedge (stripMap (T.map b)) z (0, 1)
          let r := mfderiv IP Iₖ (stripMap (projectMap (T.map b))) z (1, 0) +
            (Q k).complexStructure.tangentEndomorphism (z.2, stripMap (projectMap (T.map b)) z)
              (stripTimeDerivative (Q k) (projectMap (T.map b)) z)
          ((s.1.1 + Complex.I * t.1.1, r.1), r.2) := by
  let U : Set Edge := (fun x : Edge ↦ x.1.1) ⁻¹' nativeCylindricalEndNeighborhood c k
  have hU : IsOpen U := (isOpen_nativeCylindricalEndNeighborhood c k).preimage
    (continuous_fst.comp continuous_fst)
  obtain ⟨ε,hε,_,hMaps⟩ := T.exists_stripMap_mem_open_of_smallValue hU hCentre
  refine ⟨ε,hε,?_⟩
  intro b hb hSmall z hz
  have hz' : z ∈ closedStrip := ⟨hz.1.le, hz.2.le⟩
  exact nativeEnd_plateau_residual_components D h₀ Q hc k hZero
    (T.map_smooth_on_core hb) hz (hMaps b hSmall z hz')

end NativeEnd

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

/-- info: 'JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.plateau_residual_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.plateau_residual_components

/-- info: 'JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.nativeEnd_plateau_residual_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.nativeEnd_plateau_residual_components

/-- info: 'JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.exists_nativeEnd_plateau_split_on_nearbyCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.exists_nativeEnd_plateau_split_on_nearbyCore
