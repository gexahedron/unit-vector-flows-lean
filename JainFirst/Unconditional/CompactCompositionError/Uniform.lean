module

public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Unconditional.CompactCompositionError.Physical
public import JainFirst.Unconditional.CompactCompositionError.Restored
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The estimate is uniform on every finite retained family of actual matched pairs, even when the middle data and the two selected comparisons vary with its index. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open MeasureTheory JainFirst.NativeInterface.V2
  JainFirst.Validation.CompositionWindowFourths
  JainFirst.Validation.HomotopyCompositionResidual
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μ" => (volume.restrict openStrip)

open JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.ContinuationBreakingFrames
set_option synthInstance.maxHeartbeats 260000
variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

namespace RoundTrip.Matched

variable {R : RoundTrip E} (p : R.Matched)

/-- The weighted physical residual in the actual sphere-product inclusion. -/
def weighted (δ T : ℝ) : Point → Amb :=
  weightedPhysical δ (physicalResidual J (R.datum T) (p.preglue T))

/-- The measured strip function has an actual representative of small norm. -/
def Small (δ ε T : ℝ) : Prop :=
  ∃ e : StripLp (E := Amb) 4, (e : Point → Amb) =ᵐ[μ] p.weighted δ T ∧ ‖e‖ < ε

theorem small {δ : ℝ} (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, p.Small δ ε T := by
  have h := selected_physical_small R.forward R.reverse R.bf R.br R.c
    p.chart p.left p.right J hδ (rate_of_transverse R.transverse) hε
  exact h.mono fun _ hh ↦ hh.2

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]

/-- Every equation with the given fixed coefficient data is evaluated
at its own centre and in its own completed target. -/
def FramedSmall (A : FixedCoefficients J F) (δ ε T : ℝ) : Prop :=
  ∀ W : FramedSectionAt (R.datum T) δ (fun _ ↦ R.lower) (fun _ ↦ R.upper)
    (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)
    p.input.val p.output.val A (p.preglue T), ‖W.sectionMap 0‖ < ε

theorem framed_small (A : FixedCoefficients J F) {δ : ℝ} (hδ : 0 ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, p.FramedSmall A δ ε T :=
  selected_section_small R.forward R.reverse R.bf R.br R.c p.chart p.left p.right J
    R.transverse hδ A (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high) hε

end RoundTrip.Matched

/-- For example take the three based round trips at the two sphere
ends and the ordinary torus. The same lower bound on the neck works
for every retained matched pair in every one of them. -/
theorem uniform_compact_composition {ι : Type*} [Finite ι] (R : ι → RoundTrip E)
    {P : ι → Type*} [∀ j, Finite (P j)] (p : ∀ j, P j → (R j).Matched)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ j, ∀ b : P j, (p j b).Small δ ε T :=
  eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦ (p j b).small hδ.le hε

theorem uniform_compact_framed {ι : Type*} [Finite ι] (R : ι → RoundTrip E)
    {P : ι → Type*} [∀ j, Finite (P j)] (p : ∀ j, P j → (R j).Matched)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace (F × (Point →L[ℝ] F))]
    (A : ∀ j, P j → FixedCoefficients J F)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ j, ∀ b : P j, (p j b).FramedSmall (A j b) δ ε T :=
  eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦
    (p j b).framed_small (A j b) hδ.le hε

end JainFirst.Unconditional.CompactCompositionError
