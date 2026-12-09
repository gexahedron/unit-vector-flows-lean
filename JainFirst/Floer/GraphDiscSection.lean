module

public import JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiTube

/-!
# Constructed native graph-disc section data

The neighbourhood, represented core, nonlinear physical map, original
boundary support and genuine CR section stay in a single datum. The
finite-product constructor below builds this datum from the previously
proved factor constructions on the original raw-jet completion.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- A section with its actual original tube and physical readout.  The
geometric constructors produce these witnesses together. -/
structure GraphDiscSection (P : ℂ → Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (centre : ℂ → M) (support : Set M) where
  U : Set W(P)
  core : Set W(P)
  map : W(P) → ℂ → M
  frame : ∀ x z, TangentSpace I (map x z) ≃L[ℝ] E
  residual : W(P) → Lp E p μ
  open_U : IsOpen U
  zero_core : 0 ∈ core
  core_subset : core ⊆ U
  core_dense : U ⊆ closure core
  map_zero : map 0 = centre
  tube : TubularChartRealization (I := I) closedDisc μ p jet
    (ContinuousLinearMap.id ℝ W(P)) W(P).subtypeL
    (fun _ ↦ (0 : Fin 0 → ℝ)) U core map
  boundary : ∀ x ∈ U, ∀ w : Circle, map x w ∈ support
  core_smooth : ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map x) closedDisc
  residual_smooth : ContDiffOn ℝ ∞ residual U
  residual_zero : residual 0 = 0
  residual_physical : ∀ x ∈ core, residual x =ᵐ[μ] fun z ↦
    roundDiscPhysicalResidual (map x) z (frame x z) J

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Genuine construction of the whole graph-product section: the same
finite-radius neighbourhood serves the actual original tube, support,
smooth core, nonlinear residual and its physical CR identity. -/
theorem exists_graphDiscPiSection (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M)
    (d : ∀ i, GraphDiscSection (p := p) (P i) (A i) (centre i) (support i)) :
    Nonempty (GraphDiscSection (p := p) (graphDiscPiPlanes P) J
      (fun z i ↦ centre i z) (Set.pi Set.univ support)) := by
  obtain ⟨U, core, hU, h0, hC, hD, hUi, hCi, hT⟩ :=
    exists_graphDiscPi_tubularRealization (P := P)
      (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
      (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  let G := graphDiscPiDomainEquiv (p := p) P
  let m := graphDiscPiMap (fun i ↦ (d i).map)
  refine ⟨{
    U := U, core := core, map := m,
    frame := fun x ↦ graphDiscPiFrame (m x) (fun i ↦ (d i).frame (G x i)),
    residual := graphDiscPiResidual P (fun i ↦ (d i).residual),
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := hT, boundary := ?_, core_smooth := ?_,
    residual_smooth := graphDiscPiResidual_contDiffOn P (fun i ↦ (d i).residual_smooth) hUi,
    residual_zero := graphDiscPiResidual_zero P _ (fun i ↦ (d i).residual_zero),
    residual_physical := ?_
  }⟩
  · funext z i
    change (d i).map (G 0 i) z = centre i z
    rw [G.map_zero]
    exact congrFun (d i).map_zero z
  · intro x hx w i hi
    exact (d i).boundary (G x i) (hUi x hx i) w
  · intro x hx
    exact contMDiffOn_pi_iff.2 fun i ↦ (d i).core_smooth (G x i) (hCi x hx i)
  · intro x hx
    exact graphDiscPiResidual_ae_physical P A J hJ (fun i ↦ (d i).map)
      (fun i ↦ (d i).frame) (fun i ↦ (d i).residual) x
      (fun i ↦ (d i).core_smooth (G x i) (hCi x hx i))
      (fun i ↦ (d i).residual_physical (G x i) (hCi x hx i))

end JainFirst.NativeInterface.V2
