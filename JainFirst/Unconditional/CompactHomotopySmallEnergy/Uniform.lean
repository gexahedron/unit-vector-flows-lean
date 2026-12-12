module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Reading
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Long
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ExactCollars
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.NativeInterface.V2.Data

/-!
# One threshold for the whole family

Compactness of the target bounds every original physical strip. We may
shrink each mass threshold and enlarge each derivative constant. This
gives common constants for the five families used to read the equation.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)

open Function MeasureTheory Floer.V4 StripCompactness NativeInterface.V2
  ContinuationEndWindowPassage ContinuationCentralSmallEnergy

/-- Uniform validity after reducing the mass and increasing the bound. -/
def Uniform (P : ℝ → ℝ → Prop) : Prop :=
  ∃ d > 0, ∃ C ≥ 0, ∀ δ ≤ d, ∀ K ≥ C, P δ K

theorem Uniform.and {P Q : ℝ → ℝ → Prop} (hp : Uniform P) (hq : Uniform Q) :
    Uniform (fun δ C ↦ P δ C ∧ Q δ C) := by
  obtain ⟨d,hd,C,hC,h⟩ := hp
  obtain ⟨e,he,B,hB,g⟩ := hq
  refine ⟨min d e,lt_min hd he,max C B,hC.trans (le_max_left _ _),?_⟩
  intro δ hδ K hK
  exact ⟨h δ (hδ.trans (min_le_left _ _)) K ((le_max_left _ _).trans hK),
    g δ (hδ.trans (min_le_right _ _)) K ((le_max_right _ _).trans hK)⟩

/-- The native statement at a given source point and radius. -/
def EstimateAt (D : ContinuationData form) (L U : Set M) (z : R2) (r δ C : ℝ) : Prop :=
  ∀ {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U) input output),
    z ∈ closedStrip →
    r^2 + ∫ q in relativeBall z r, continuationDensity D u.map q < δ →
    r^2 * ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ stripMap u.map)
      closedStrip z‖^2 ≤ C * (r^2 + ∫ q in relativeBall z r, continuationDensity D u.map q)

/-- Every strip of the original family, with both full endpoint chords. -/
def AllNecks (L U : Set M) (δ C : ℝ) : Prop :=
  ∀ T ≥ 0, ∀ (z : R2) (r : ℝ), 0 < r → r ≤ 1/4 →
    EstimateAt (selectedCompactRelativeData Qf Qr bf br T c) L U z r δ C

def ForReadings (F : SmoothFamily form) (L U : Set M) (δ C : ℝ) : Prop :=
  ∀ (D : ContinuationData form) (z : R2) (r : ℝ), 0 < r → r ≤ 1/4 → Reads D L z r F →
    EstimateAt D L U z r δ C

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]

/-- Apply the local family theorem to actual compact branes. -/
theorem uniform_for_readings
    (hl : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (hu : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (F : SmoothFamily form) :
    Uniform (ForReadings F low.support high.support) := by
  let _ : IsManifold low.model ∞ low.carrier := hl.1
  let _ : IsManifold high.model ∞ high.carrier := hu.1
  obtain ⟨d,hd,C,hC,h⟩ := exists_uniform_fixed_reading_gradient
    (sphereProductInclusion_contMDiff (Dart E)) (sphereProductInclusion_isometry (Dart E)).isEmbedding
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate F
    hl.2.1 hu.2.1 hl.2.2.isClosed hu.2.2.isClosed
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (3/2))) (isCompact_univ : IsCompact (univ : Set M))
  refine ⟨d,hd,C,hC,?_⟩
  intro δ hδ K hK D z r hr hr4 hread input output u hz hmass
  obtain ⟨a,ha,y,s,hy,hrd⟩ := hread
  have hb := h a ha u hrd hz hy hr hr4 (mapsTo_univ _ _) (hmass.trans_le hδ)
  exact hb.trans (mul_le_mul_of_nonneg_right hK
    (add_nonneg (sq_nonneg r) (continuation_ball_mass_nonneg u z r)))

theorem uniform_compact_gradient
    (hl : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (hu : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate) :
    Uniform (AllNecks Qf Qr bf br c low.support high.support) := by
  have h := uniform_for_readings low high hl hu
  let F := neckFamily Qf Qr bf br c
  obtain ⟨d,hd,C,hC,hg⟩ :=
    ((h (sourceShiftSmoothFamily F (-(1/2)))).and (h (sourceShiftSmoothFamily F (3/2)))).and
      ((h (SmoothFamily.constant (Qf.family.data bf))).and
        ((h (SmoothFamily.constant (Qr.family.data br))).and (h (middleFamily Qf c))))
  refine ⟨d,hd,C,hC,?_⟩
  intro δ hδ K hK T hT z r hr hr4
  obtain ⟨⟨hs₀,hs₁⟩,hl',hr',hm⟩ := hg δ hδ K hK
  rcases le_total T (3/2) with ht | ht
  · rcases short_reading Qf Qr bf br c ⟨hT,ht⟩ low.support z hr4 with h₀ | h₁
    · exact hs₀ _ _ _ hr hr4 h₀
    exact hs₁ _ _ _ hr hr4 h₁
  rcases long_reading Qf Qr bf br c ht low.support z hr4 with hL | hR | hM
  · exact hl' _ _ _ hr hr4 hL
  · exact hr' _ _ _ hr hr4 hR
  exact hm _ _ _ hr hr4 hM

end JainFirst.Unconditional.CompactHomotopySmallEnergy
