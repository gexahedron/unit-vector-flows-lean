module

public import JainFirst.Pairwise.NativeCylindricalTraceArea
public import JainFirst.Native.GluingConstantStrip
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# The literal fixed-boundary cobordism strip carriers

The lower side is one stationary planar graph times the selected moved
compact brane. The upper side is the actual cylindrical edge trace times
the remaining factors. In the zero-Hamiltonian problem the end chords are
the full constant paths at the literal intersections.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The selected planar graph, with its literal horizontal parameter. -/
def cobordismFixedPlanarParam (σ : ℝ → ℝ) (x : ℝ) : ℂ :=
  ⟨x, σ x⟩

@[simp] theorem cobordismFixedPlanarParam_re (σ : ℝ → ℝ) (x : ℝ) :
    (cobordismFixedPlanarParam σ x).re = x := rfl

@[simp] theorem cobordismFixedPlanarParam_im (σ : ℝ → ℝ) (x : ℝ) :
    (cobordismFixedPlanarParam σ x).im = σ x := rfl

theorem contDiff_cobordismFixedPlanarParam {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (cobordismFixedPlanarParam σ) := by
  have hre : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have him : ContDiff ℝ ∞ (fun x : ℝ ↦ (σ x : ℂ) * Complex.I) :=
    (hre.comp hσ).mul contDiff_const
  have h : (fun x : ℝ ↦ (x : ℂ) + (σ x : ℂ) * Complex.I) = cobordismFixedPlanarParam σ := by
    funext x
    apply Complex.ext <;> simp [cobordismFixedPlanarParam, Complex.mul_re, Complex.mul_im]
  rw [← h]
  exact hre.add him

/-- Every selected smooth test graph is a genuine smooth embedding. -/
def cobordismFixedPlanarEmbedding {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    SmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ℝ ℂ :=
  by
    have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (cobordismFixedPlanarParam σ) :=
      (contDiff_cobordismFixedPlanarParam hσ).contMDiff
    have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 Complex.re := Complex.reCLM.contDiff.contMDiff
    have hl : LeftInverse Complex.re (cobordismFixedPlanarParam σ) := cobordismFixedPlanarParam_re σ
    exact SmoothEmbedding.ofIsSmoothEmbedding _
      ⟨hf.isImmersion_of_leftInverse (by simp)
        (fun _ ↦ (hg _).mdifferentiableAt one_ne_zero) hl,
        hl.isEmbedding hg.continuous hf.continuous⟩

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᶜ" => 𝓘(ℝ, ℂ)
local notation "Iₜ" => (ModelWithCorners.prod Iᶜ Iₚ)
local notation "Iᵥ" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The ambient is grouped as the actual edge trace times the product of
the remaining factors. The planar projection is its first coordinate. -/
abbrev CobordismFixedBoundaryAmbient (N : Type*) := (ℂ × Pair) × N

/-- Literal stationary lower boundary, expressed in the edge-first product. -/
def cobordismFixedBoundaryLower (σ : ℝ → ℝ) (P' : Set (Pair × N)) :
    Set (CobordismFixedBoundaryAmbient N) :=
  {z | z.1.1 ∈ range (cobordismFixedPlanarParam σ) ∧ (z.1.2, z.2) ∈ P'}

/-- Literal upper boundary: the particular cylindrical trace times the
remaining factors, not a homotopic comparison carrier. -/
abbrev cobordismFixedBoundaryUpper {R : ℝ} (hR : 0 < R) (rest : Set N) :
    Set (CobordismFixedBoundaryAmbient N) :=
  cylindricalTrace hR ×ˢ rest

/-- The fixed lower support has the actual smooth product parametrization
with the selected moved brane. -/
def cobordismFixedBoundaryLowerEmbedding
    {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (P' : SmoothEmbedding I₀ (ModelWithCorners.prod Iₚ I) ∞ N₀ (Pair × N)) :
    SmoothEmbedding (𝓘(ℝ).prod I₀) (ModelWithCorners.prod Iₜ I) ∞ (ℝ × N₀) (CobordismFixedBoundaryAmbient N) := by
  let e := (cobordismFixedPlanarEmbedding hσ).prodMap P'
  let a := (Diffeomorph.prodAssocOfModels Iᶜ Iₚ I ℂ Pair N ∞).symm
  exact SmoothEmbedding.ofIsSmoothEmbedding (a ∘ e)
    (a.isSmoothEmbedding_comp (by simp) e.isSmoothEmbedding)

@[simp] theorem cobordismFixedBoundaryLowerEmbedding_apply
    {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (P' : SmoothEmbedding I₀ (ModelWithCorners.prod Iₚ I) ∞ N₀ (Pair × N)) (p : ℝ × N₀) :
    cobordismFixedBoundaryLowerEmbedding hσ P' p =
      ((cobordismFixedPlanarParam σ p.1, (P' p.2).1), (P' p.2).2) := by
  simp [cobordismFixedBoundaryLowerEmbedding, cobordismFixedPlanarEmbedding]

theorem cobordismFixedBoundaryLowerEmbedding_range
    {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (P' : SmoothEmbedding I₀ (ModelWithCorners.prod Iₚ I) ∞ N₀ (Pair × N)) :
    range (cobordismFixedBoundaryLowerEmbedding hσ P') =
      cobordismFixedBoundaryLower σ (range P') := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨p, rfl⟩
    rw [cobordismFixedBoundaryLowerEmbedding_apply]
    exact ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨p, hp⟩⟩
    refine ⟨(s,p), ?_⟩
    rw [cobordismFixedBoundaryLowerEmbedding_apply, hs, hp]

section Upper

variable {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold Iᵥ ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The actual smooth upper parametrization on the previously constructed
native cylindrical atlas, with all remaining factors unchanged. -/
def cobordismFixedBoundaryUpperEmbedding (Q : SmoothEmbedding I₁ I ∞ N₁ N) :
    SmoothEmbedding (ModelWithCorners.prod Iᵥ I₁) (ModelWithCorners.prod Iₜ I) ∞ (cylindricalTrace hR × N₁)
      (CobordismFixedBoundaryAmbient N) :=
  (SmoothEmbedding.ofIsSmoothEmbedding _ (cylindricalTraceSmoothAtlas_isLagrangian hR (Fact.out (p := R < 1 / 8))).isSmoothEmbedding).prodMap Q

omit [FiniteDimensional ℝ E] [I.Boundaryless] [I₁.Boundaryless] in
@[simp] theorem cobordismFixedBoundaryUpperEmbedding_apply (Q : SmoothEmbedding I₁ I ∞ N₁ N)
    (p : cylindricalTrace hR × N₁) :
    cobordismFixedBoundaryUpperEmbedding hR Q p = (p.1.val, Q p.2) := by
  simp [cobordismFixedBoundaryUpperEmbedding]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [I₁.Boundaryless] in
theorem cobordismFixedBoundaryUpperEmbedding_range (Q : SmoothEmbedding I₁ I ∞ N₁ N) :
    range (cobordismFixedBoundaryUpperEmbedding hR Q) =
      cobordismFixedBoundaryUpper hR (range Q) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨p, rfl⟩
    rw [cobordismFixedBoundaryUpperEmbedding_apply]
    exact ⟨p.1.property, ⟨p.2, rfl⟩⟩
  · rintro ⟨hz, ⟨p, hp⟩⟩
    refine ⟨(⟨z.1, hz⟩, p), ?_⟩
    rw [cobordismFixedBoundaryUpperEmbedding_apply, hp]

end Upper

section ActualStrips

variable {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
  {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)} (A : StripData form)
  {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P') (cobordismFixedBoundaryUpper hR rest)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- In the actual zero-Hamiltonian problem, every end face is at the literal
intersection point for its entire time interval. -/
theorem cobordismFixedBoundary_actual_end_faces
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) (u : Strip A input output) :
    (∀ t, u.map (chordStart, t) = output.val chordStart) ∧
      (∀ t, u.map (chordFinish, t) = input.val chordStart) := by
  refine ⟨fun t ↦ (u.atOutput t).trans ?_, fun t ↦ (u.atInput t).trans ?_⟩
  · exact Native.Gluing.chord_constant_of_zeroHamiltonian A hA output t
  · exact Native.Gluing.chord_constant_of_zeroHamiltonian A hA input t

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Distinct actual planar fibres exclude a stationary strip, without
using any regularity, transversality, or index input. -/
theorem cobordismFixedBoundary_crossFibre_nonstationary
    (hA : ∀ t x, A.hamiltonian (t, x) = 0) (u : Strip A input output)
    (h : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1) :
    u.Nonstationary := by
  by_contra hu
  exact h (congrArg (fun c : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
    (cobordismFixedBoundaryUpper hR rest) ↦ (c.val chordStart).1.1)
    (Native.Gluing.stationary_strip_endpoints A hA u hu))

end ActualStrips

end JainFirst.Pairwise
