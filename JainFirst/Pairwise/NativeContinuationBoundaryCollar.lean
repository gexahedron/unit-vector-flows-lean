module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
public import JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# The collar of the same original native continuation strip

All statements concern the supplied full-product native strip. The lower
track is identified pointwise with its actual graph clock, while the
Hamiltonian, complex structure, upper track and complete end chords remain
unchanged. Smoothness is asserted in physical strip coordinates only.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "A" => CobordismFixedBoundaryAmbient N

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I)
    (CobordismFixedBoundaryAmbient N)} {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient N)}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient N)}

/-- The compactified side band of the literal lower boundary of the given strip. -/
def nativeCollar (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (q : ChordInterval × ℝ) : A :=
  collar σ₀ σ₁ clock (fun c ↦ u.map (c, chordStart)) q

/-- The same side band read in physical strip coordinates. -/
def physicalCollar (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (q : ℝ × ℝ) : A :=
  collar σ₀ σ₁ (fun s ↦ clock (stripParameter s))
    (fun s ↦ stripMap u.map (s, 0)) q

theorem physicalCollar_eq_native (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (q : ℝ × ℝ) :
    physicalCollar σ₀ σ₁ clock u q =
      nativeCollar σ₀ σ₁ clock u (stripParameter q.1, q.2) := by
  simp only [physicalCollar, nativeCollar, collar, stripMap, chordParameter, projIcc_left]

@[simp] theorem nativeCollar_compactFactor (σ₀ σ₁ : ℝ → ℝ)
    (clock : ChordInterval → ℝ) (u : ContinuationStrip D lower upper input output)
    (q : ChordInterval × ℝ) :
    ((nativeCollar σ₀ σ₁ clock u q).1.2, (nativeCollar σ₀ σ₁ clock u q).2) =
      ((u.map (q.1, chordStart)).1.2, (u.map (q.1, chordStart)).2) := rfl

theorem nativeCollar_one (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) (c : ChordInterval) :
    nativeCollar σ₀ σ₁ clock u (c, 1) = u.map (c, chordStart) := by
  apply collar_one σ₀ σ₁ clock (fun c ↦ u.map (c, chordStart)) K c
  rw [← hlower c]
  exact u.atLower c

theorem nativeCollar_zero_mem (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) (c : ChordInterval) :
    nativeCollar σ₀ σ₁ clock u (c, 0) ∈ cobordismFixedBoundaryLower σ₀ K := by
  apply collar_zero_mem σ₀ σ₁ clock (fun c ↦ u.map (c, chordStart)) K c
  rw [← hlower c]
  exact u.atLower c

/-- The full output-side collar path is determined by the original output
chord and original clock value, with no new endpoint selected. -/
theorem nativeCollar_atOutput (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (t : ℝ) :
    nativeCollar σ₀ σ₁ clock u (chordStart, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height σ₀ σ₁ (t * clock chordStart))
          (output chordStart).1.1.re, (output chordStart).1.2),
        (output chordStart).2) := by
  simp only [nativeCollar, collar, u.atOutput]

/-- The full input-side collar path uses the original input chord. -/
theorem nativeCollar_atInput (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (t : ℝ) :
    nativeCollar σ₀ σ₁ clock u (chordFinish, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height σ₀ σ₁ (t * clock chordFinish))
          (input chordStart).1.1.re, (input chordStart).1.2),
        (input chordStart).2) := by
  simp only [nativeCollar, collar, u.atInput]

theorem continuous_nativeCollar {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output) :
    Continuous (nativeCollar σ₀ σ₁ clock u) :=
  continuous_collar h₀ h₁ hclock
    (u.map.continuous.comp (continuous_id.prodMk continuous_const))

/-- Closed-strip regularity gives smoothness of the entire physical lower
boundary, not just of the planar projection. -/
theorem contMDiff_nativeLowerBoundary
    (u : ContinuationStrip D lower upper input output) :
    ContMDiff 𝓘(ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ (fun s : ℝ ↦ stripMap u.map (s, 0)) := by
  let line (s : ℝ) : ℝ × ℝ := (s, 0)
  have hline : MapsTo line univ closedStrip := fun _ _ ↦ by simp [line]
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ line :=
    (show ContDiff ℝ ∞ line from contDiff_id.prodMk contDiff_const).contMDiff
  exact contMDiffOn_univ.mp (u.smooth.comp hs.contMDiffOn hline)

theorem contMDiff_physicalCollar {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    {clock : ChordInterval → ℝ}
    (hclock : ContDiff ℝ ∞ (fun s ↦ clock (stripParameter s)))
    (u : ContinuationStrip D lower upper input output) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ (physicalCollar σ₀ σ₁ clock u) :=
  contMDiff_collar h₀ h₁ hclock (contMDiff_nativeLowerBoundary u)

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
