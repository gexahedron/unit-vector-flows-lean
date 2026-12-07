module

public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Floer.PlanarGraphContinuation

/-!
# A literal full-product collar of a moving planar graph

The collar changes only the planar coordinate of the supplied boundary map.
Every compact coordinate, including both selected-edge sphere coordinates, is
retained. The parameter space is arbitrary; compactified continuity and physical
smoothness are separate statements. No smoothness at the compactified strip
ends is required.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P : Type*} {N : Type}

/-- The full-product side band from the fixed graph to the literal moving
boundary. All compact coordinates are those of the original boundary point. -/
def collar (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N) (q : P × ℝ) :
    CobordismFixedBoundaryAmbient N :=
  ((cobordismFixedPlanarParam
      (PlanarGraphContinuation.height σ₀ σ₁ (q.2 * clock q.1))
      (boundary q.1).1.1.re, (boundary q.1).1.2), (boundary q.1).2)

@[simp] theorem collar_compactFactor (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N) (q : P × ℝ) :
    ((collar σ₀ σ₁ clock boundary q).1.2,
      (collar σ₀ σ₁ clock boundary q).2) =
      ((boundary q.1).1.2, (boundary q.1).2) := rfl

@[simp] theorem collar_planar_re (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N) (q : P × ℝ) :
    (collar σ₀ σ₁ clock boundary q).1.1.re = (boundary q.1).1.1.re := rfl

@[simp] theorem collar_zero (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N) (c : P) :
    collar σ₀ σ₁ clock boundary (c, 0) =
      ((cobordismFixedPlanarParam σ₀ (boundary c).1.1.re,
        (boundary c).1.2), (boundary c).2) := by
  have hheight : PlanarGraphContinuation.height σ₀ σ₁ 0 = σ₀ := by
    funext x
    simp only [PlanarGraphContinuation.height, zero_mul, add_zero]
  simp only [collar, zero_mul, hheight]

/-- At every intermediate parameter the whole point lies on the indicated
interpolating graph times the same compact lower support. -/
theorem collar_mem_lower (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N)
    (K : Set ((UnitSphere × UnitSphere) × N)) (c : P) (t : ℝ)
    (hK : ((boundary c).1.2, (boundary c).2) ∈ K) :
    collar σ₀ σ₁ clock boundary (c, t) ∈
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height σ₀ σ₁ (t * clock c)) K :=
  ⟨⟨(boundary c).1.1.re, rfl⟩, hK⟩

/-- The outer side is exactly on the original fixed lower support. -/
theorem collar_zero_mem (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N)
    (K : Set ((UnitSphere × UnitSphere) × N)) (c : P)
    (h : boundary c ∈ cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) :
    collar σ₀ σ₁ clock boundary (c, 0) ∈ cobordismFixedBoundaryLower σ₀ K := by
  rw [collar_zero]
  exact ⟨⟨(boundary c).1.1.re, rfl⟩, h.2⟩

/-- The seam is the entire original boundary point, not just its planar
projection or its compact factor. -/
theorem collar_one (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N)
    (K : Set ((UnitSphere × UnitSphere) × N)) (c : P)
    (h : boundary c ∈ cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) :
    collar σ₀ σ₁ clock boundary (c, 1) = boundary c := by
  obtain ⟨x, hx⟩ := h.1
  have hre : x = (boundary c).1.1.re := by
    simpa only [cobordismFixedPlanarParam_re] using congrArg Complex.re hx
  have hgraph : cobordismFixedPlanarParam
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c))
      (boundary c).1.1.re = (boundary c).1.1 := by
    rw [← hre]
    exact hx
  apply Prod.ext
  · apply Prod.ext
    · simpa only [collar, one_mul] using hgraph
    · rfl
  · rfl

/-- The collar is natural under every reparametrization of the supplied
boundary. This includes physical strip coordinates and relative parameters. -/
theorem collar_comp {Q : Type*} (σ₀ σ₁ : ℝ → ℝ) (clock : P → ℝ)
    (boundary : P → CobordismFixedBoundaryAmbient N) (f : Q → P) (q : Q × ℝ) :
    collar σ₀ σ₁ (clock ∘ f) (boundary ∘ f) q =
      collar σ₀ σ₁ clock boundary (f q.1, q.2) := rfl

/-- Exact projected identity with the previously proved planar collar. -/
theorem collar_planar_real (σ₀ σ₁ clock : ℝ → ℝ)
    (boundary : ℝ → CobordismFixedBoundaryAmbient N) (q : ℝ × ℝ) :
    Complex.equivRealProdCLM (collar σ₀ σ₁ clock boundary q).1.1 =
      PlanarGraphContinuation.collar σ₀ σ₁ clock
        (fun s ↦ (boundary s).1.1.re) q := rfl

section Continuous

variable [TopologicalSpace P] [TopologicalSpace N]

/-- Continuity uses only the supplied compactified boundary and clock. -/
theorem continuous_collar {σ₀ σ₁ : ℝ → ℝ} (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : P → ℝ} (hclock : Continuous clock)
    {boundary : P → CobordismFixedBoundaryAmbient N} (hb : Continuous boundary) :
    Continuous (collar σ₀ σ₁ clock boundary) := by
  have hb' : Continuous (fun q : P × ℝ ↦ boundary q.1) :=
    hb.comp continuous_fst
  have hx : Continuous (fun q : P × ℝ ↦ (boundary q.1).1.1.re) :=
    Complex.continuous_re.comp hb'.fst.fst
  have hy : Continuous (fun q : P × ℝ ↦
      PlanarGraphContinuation.height σ₀ σ₁ (q.2 * clock q.1)
        (boundary q.1).1.1.re) :=
    (h₀.comp hx).add
      ((continuous_snd.mul (hclock.comp continuous_fst)).mul
        ((h₁.comp hx).sub (h₀.comp hx)))
  exact ((Complex.equivRealProdCLM.symm.continuous.comp
    (hx.prodMk hy)).prodMk hb'.fst.snd).prodMk hb'.snd

end Continuous

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]


/-- Full physical smoothness on the uncompactified collar. It retains all
sphere factors and does not posit smoothness at either compactified end. -/
theorem contMDiff_collar {σ₀ σ₁ clock : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hclock : ContDiff ℝ ∞ clock)
    {boundary : ℝ → CobordismFixedBoundaryAmbient N}
    (hb : ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ (collar σ₀ σ₁ clock boundary) := by
  have hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞
      (fun q : ℝ × ℝ ↦ boundary q.1) :=
    hb.comp (show ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1) from contDiff_fst).contMDiff
  have hz : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℝ ↦ (boundary q.1).1.1) :=
    contMDiff_fst.comp (contMDiff_fst.comp hb')
  have hx : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (boundary q.1).1.1.re) :=
    Complex.reCLM.contDiff.comp (contMDiff_iff_contDiff.mp hz)
  have hy : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      PlanarGraphContinuation.height σ₀ σ₁ (q.2 * clock q.1)
        (boundary q.1).1.1.re) :=
    (h₀.comp hx).add
      ((contDiff_snd.mul (hclock.comp contDiff_fst)).mul
        ((h₁.comp hx).sub (h₀.comp hx)))
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℝ ↦ (collar σ₀ σ₁ clock boundary q).1.1) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk hy)).contMDiff
  exact (hp.prodMk (contMDiff_snd.comp (contMDiff_fst.comp hb'))).prodMk
    (contMDiff_snd.comp hb')

end Smooth

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
