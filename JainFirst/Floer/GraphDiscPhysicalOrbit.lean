module

public import JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# Literal source-reparametrization jets on the selected graph-disc section

The two vectors retained by a source normalization must be the derivatives
of the physical marked conformal action.  A smooth model field and its
pointwise physical identification retain this information through products
and coordinate changes.  The resulting jet identity is the original
endpoint identity, including both Cartesian derivative slots.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The two actual infinitesimal conformal fields fixing the mark at one. -/
def graphDiscMarkedSource (j : Fin 2) (z : ℂ) : ℂ :=
  if j = 0 then 1 - z ^ 2 else Complex.I * (1 - z) ^ 2

/-- Read the two already retained kernel vectors, without selecting a new
normalization or a different complement. -/
def graphDiscNormalizationOrbit {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} (N : GraphDiscSliceNormalization A) (j : Fin 2) : X :=
  if j = 0 then N.orbit₀ else N.orbit₁

/-- A completed vector is represented by a smooth model field which is
the physical source velocity on the open disc. This uses the literal
original raw-jet completion and actual manifold derivative. -/
def GraphDiscPhysicalOrbit (P : ℂ → Submodule ℝ E) (u : ℂ → M)
    (frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] E)
    (x : W(P)) (v : ℂ → ℂ) : Prop :=
  ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
    (x.val : ℂ → E × E × E) =ᵐ[μ] jet ξ ∧
    ∀ z ∈ openDisc, ξ z = frame z
      (mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (v z)))

/-- The model-field formulation implies exactly the physical jet
identity required by the original marked-disc endpoint predicate. -/
theorem GraphDiscPhysicalOrbit.raw_physical
    {P : ℂ → Submodule ℝ E} {u : ℂ → M}
    {frame : ∀ z, TangentSpace I (u z) ≃L[ℝ] E}
    {x : W(P)} {v : ℂ → ℂ} (h : GraphDiscPhysicalOrbit P u frame x v) :
    (x.val : ℂ → E × E × E) =ᵐ[μ] jet (fun z ↦ frame z
      (mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (v z)))) := by
  obtain ⟨ξ, _, hraw, hphys⟩ := h
  let η : ℂ → E := fun z ↦ frame z
    (mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (v z)))
  have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [hraw, ho] with z hz hzo
  have he : ξ =ᶠ[𝓝 z] η :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hzo) (fun w hw ↦ hphys w hw)
  have hd := he.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := closedDisc)
  change x.val z = jet η z
  rw [hz]
  simp only [surfaceJet, hphys z hzo, hd]
  rfl

/-- A constant physical disc has zero source velocity, represented by
the literal zero of every completed raw-jet source. -/
theorem graphDiscPhysicalOrbit_constant (P : ℂ → Submodule ℝ E) (y : M)
    (frame : ∀ _z : ℂ, TangentSpace I y ≃L[ℝ] E) (v : ℂ → ℂ) :
    GraphDiscPhysicalOrbit (p := p) P (fun _ ↦ y) frame 0 v := by
  refine ⟨0, contDiffOn_const, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero (E × E × E) p μ] with z hz
    change (0 : Lp (E × E × E) p μ) z = jet (0 : ℂ → E) z
    rw [hz]
    simp [surfaceJet, compactDiscNorm]
    rfl
  · intro z hz
    simp only [Pi.zero_apply, mfderivWithin_const, zero_apply, map_zero]

variable [IsManifold I ∞ M]

/-- One full physical nonlinear section with the actual two source
orbits and the same retained normalization and derivative. -/
structure GraphDiscPhysicalSlicedSection (P : ℂ → Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (centre : ℂ → M) (support : Set M)
    (k : ℤ) extends GraphDiscSlicedRegularSection (p := p) P J centre support k where
  physical_orbit : ∀ j : Fin 2, GraphDiscPhysicalOrbit P (map 0) (frame 0)
    (graphDiscNormalizationOrbit normalization j) (graphDiscMarkedSource j)

namespace GraphDiscPhysicalSlicedSection

variable {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
  {centre : ℂ → M} {support : Set M} {k : ℤ}
  (d : GraphDiscPhysicalSlicedSection (p := p) P J centre support k)

/-- Both endpoint source-orbit clauses use exactly this section's map,
frame, completed source and normalization. -/
theorem orbit_raw_physical (j : Fin 2) :
    ((graphDiscNormalizationOrbit d.normalization j).val : ℂ → E × E × E) =ᵐ[μ]
      jet (fun z ↦ d.frame 0 z
        (mfderivWithin 𝓘(ℝ, ℂ) I (d.map 0) closedDisc z
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (graphDiscMarkedSource j z)))) :=
  (d.physical_orbit j).raw_physical

end GraphDiscPhysicalSlicedSection

end JainFirst.NativeInterface.V2
