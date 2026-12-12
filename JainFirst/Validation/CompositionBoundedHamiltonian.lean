module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import Mathlib.Tactic.Linarith

/-!
The full translatedData Hamiltonian vector at the actual displaced target
of the fixed-anchor readout.  The two longitudinal variables are clipped
separately and are coefficient channels, not source reparameterizations.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Validation.CompositionBoundedHamiltonian

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 4600000

local notation "Point" => (ℝ × ℝ)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters

/-- The actual input is (left clock, right clock, relative scale, time). -/
def compositionHChannels (T : ℝ) (z : Point) : Clock :=
  ((continuationBoundedLength 2 (z.1 + T), continuationBoundedLength 2 (z.1 - T)),
    (JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, z.2))

/-- A single compact carrier is valid for both moving clocks, independently
of the unbounded neck and the physical longitudinal coordinate. -/
theorem exists_compact_compositionHChannels :
    ∃ C : Set Clock, IsCompact C ∧ ∀ (T : ℝ), 1 ≤ T → ∀ z ∈ JainFirst.Floer.closedStrip,
      compositionHChannels T z ∈ C := by
  obtain ⟨ℓ, hℓ, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := 2) (by norm_num)
  let L := range ℓ
  have hL : IsCompact L := isCompact_range ℓ.continuous
  refine ⟨(L ×ˢ L) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
    (hL.prod hL).prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
  intro T hT z hz
  exact ⟨⟨⟨stripParameter (z.1 + T), hℓ _⟩, ⟨stripParameter (z.1 - T), hℓ _⟩⟩,
    ⟨⟨JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_nonneg T, JainFirst.Pairwise.NativeRelativeContinuation.relativeScale_le_one (zero_le_one.trans hT)⟩, hz⟩⟩

section Formula

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ) (c : Λ × Λ)

/-- The fixed formula includes both finite parameter variations, not their
a=0 values. Each clock remains an independent real variable. -/
def boundedHamiltonian (p : Clock) (x : M) : ℝ :=
  A.hamiltonian (p.2.2, x) -
    (Kplus.perturbation (bplus + p.2.1 • c.1) ((p.1.1, p.2.2), x) +
      Kminus.perturbation (bminus + p.2.1 • c.2) ((p.1.2, p.2.2), x))

private theorem perturbation_at_clippedClock
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (b : Λ) (r t : ℝ) (x : M) :
    F.perturbation b ((continuationBoundedLength 2 r, t), x) =
      F.perturbation b ((r, t), x) := by
  by_cases h₀ : r ≤ -(2 : ℝ)
  · have h₁ := continuationBoundedLength_le_left (by norm_num : (0 : ℝ) ≤ 2) h₀
    rw [perturbation_zero_negative F b (by linarith : continuationBoundedLength 2 r ≤ 0),
      perturbation_zero_negative F b (by linarith : r ≤ 0)]
  by_cases h₁ : (2 : ℝ) ≤ r
  · have hd := le_continuationBoundedLength_right (by norm_num : (0 : ℝ) ≤ 2) h₁
    rw [perturbation_zero_positive F b (by linarith : 1 ≤ continuationBoundedLength 2 r),
      perturbation_zero_positive F b (by linarith : 1 ≤ r)]
  have hm : r ∈ Icc (-(2 : ℝ)) 2 := ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩
  rw [continuationBoundedLength_eq_of_mem hm]

theorem boundedHamiltonian_eq_translatedData {T : ℝ} (hT : 1 ≤ T) (z : Point) (x : M) :
    boundedHamiltonian Kplus Kminus bplus bminus c (compositionHChannels T z) x =
      (translatedData Kplus Kminus bplus bminus T c).hamiltonian (z, x) := by
  rcases z with ⟨s, t⟩
  rw [translatedData, data_hamiltonian, gate_eq_one hT, one_mul]
  simp only [boundedHamiltonian, compositionHChannels, shiftedParameter,
    perturbation_at_clippedClock]

theorem contMDiff_boundedHamiltonian :
    ContMDiff (𝓘(ℝ, Clock).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (boundedHamiltonian Kplus Kminus bplus bminus c)) := by
  let J := 𝓘(ℝ, Clock).prod I
  have hℓ : ContMDiff J 𝓘(ℝ) ∞ (fun q : Clock × M ↦ q.1.1.1) :=
    contDiff_fst.fst.contMDiff.comp contMDiff_fst
  have hr : ContMDiff J 𝓘(ℝ) ∞ (fun q : Clock × M ↦ q.1.1.2) :=
    contDiff_fst.snd.contMDiff.comp contMDiff_fst
  have ha : ContMDiff J 𝓘(ℝ) ∞ (fun q : Clock × M ↦ q.1.2.1) :=
    contDiff_snd.fst.contMDiff.comp contMDiff_fst
  have ht : ContMDiff J 𝓘(ℝ) ∞ (fun q : Clock × M ↦ q.1.2.2) :=
    contDiff_snd.snd.contMDiff.comp contMDiff_fst
  have hp : ContMDiff J 𝓘(ℝ, Λ) ∞ (fun q : Clock × M ↦ bplus + q.1.2.1 • c.1) :=
    contMDiff_const.add (ha.smul contMDiff_const)
  have hm : ContMDiff J 𝓘(ℝ, Λ) ∞ (fun q : Clock × M ↦ bminus + q.1.2.1 • c.2) :=
    contMDiff_const.add (ha.smul contMDiff_const)
  have hP := Kplus.jointSmooth_perturbation.comp
    ((hp.prodMk (hℓ.prodMk_space ht)).prodMk contMDiff_snd)
  have hM := Kminus.jointSmooth_perturbation.comp
    ((hm.prodMk (hr.prodMk_space ht)).prodMk contMDiff_snd)
  have hA := A.hamiltonian.contMDiff.comp (ht.prodMk contMDiff_snd)
  exact hA.sub (hP.add hM)

end Formula

section Ambient

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => (CobordismFixedBoundaryAmbient (Index → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel Index))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion Index)

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ) (c : Λ × Λ)

/-- Differentiate in the ORIGINAL target and only then apply its ambient
tangent inclusion. This is the Hamiltonian vector, not the scalar value. -/
def boundedAmbientHamiltonianVector (q : Clock × Ambient) : Ambient :=
  let y := fullAmbientNormalize q.2
  mfderiv Model 𝓘(ℝ, Ambient) incl y
    (form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c q.1) y)

theorem contDiffOn_boundedAmbientHamiltonianVector (hω : form.IsNondegenerate) :
    ContDiffOn ℝ ∞ (boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c)
      (univ ×ˢ ambientSphereOpen (D := Index)) := by
  let V : Set (Clock × Ambient) := univ ×ˢ ambientSphereOpen (D := Index)
  let X (q : Clock × Target) : TangentBundle Model Target :=
    ⟨q.2, form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c q.1) q.2⟩
  have hH : ContMDiff (𝓘(ℝ, Clock).prod Model) 𝓘(ℝ) ((∞ : ℕ∞ω) + 1)
      (Function.uncurry (boundedHamiltonian Kplus Kminus bplus bminus c)) :=
    (contMDiff_boundedHamiltonian Kplus Kminus bplus bminus c).of_le (by simp)
  have hX : ContMDiff (𝓘(ℝ, Clock).prod Model) (Model).tangent ∞ X :=
    hω.contMDiff_hamiltonianVectorField_uncurry (J := 𝓘(ℝ, Clock)) (n := ∞) (by simp) hH
  have ht : ContMDiffOn 𝓘(ℝ, Clock × Ambient) 𝓘(ℝ, Clock) ∞
      (Prod.fst : Clock × Ambient → Clock) V := contDiff_fst.contDiffOn.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, Clock × Ambient) 𝓘(ℝ, Ambient) ∞
      (Prod.snd : Clock × Ambient → Ambient) V := contDiff_snd.contDiffOn.contMDiffOn
  have hn := contMDiffOn_fullAmbientNormalize.comp hy (fun _ h ↦ h.2)
  have he := ((incl).contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hX.comp_contMDiffOn (ht.prodMk hn))
  refine he.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply incl (fullAmbientNormalize q.2)
    (form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c q.1)
      (fullAmbientNormalize q.2))).symm

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same fixed readout, pushed by a separate physical planar clock
channel. No derivatives are taken in either clipped source coordinate. -/
def pushFixedReadout (readout : F × V → Ambient) : ℝ × (F × V) → Ambient :=
  shearReadout W (fun p : ℝ × F ↦ p.1) readout

/-- One fixed smooth force row on the exact displaced target of the common
readout. Evaluation at the genuine two clocks and the genuine relative
shear is the original full Hamiltonian vector at that same physical map
value, for every admitted displacement. -/
theorem exists_fixedFullHamiltonianVector_readout
    (hω : form.IsNondegenerate)
    (readout : F × V → Ambient) (hr : ContDiff ℝ ∞ readout) :
    ∃ force : Clock × (ℝ × (F × V)) → Ambient,
      ContDiffOn ℝ ∞ force
        {q | pushFixedReadout W readout q.2 ∈ ambientSphereOpen (D := Index)} ∧
      ∀ (T : ℝ), 1 ≤ T → ∀ (z : Point) (f : F) (x : V) (y₀ : Target),
        readout (f, x) = incl y₀ →
        let q : ChordInterval × ChordInterval := (stripParameter z.1, chordParameter z.2)
        let y := sectionGaugeMotion W forward 0 T q y₀
        force (compositionHChannels T z, (sectionGaugeClock forward 0 T q, (f, x))) =
          mfderiv Model 𝓘(ℝ, Ambient) incl y
            (form.hamiltonianVectorField
              (fun w ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian (z, w)) y) := by
  let Q := pushFixedReadout W readout
  have hQ : ContDiff ℝ ∞ Q := contDiff_shearReadout W contDiff_fst hr
  let H := boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c
  have hH := contDiffOn_boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c hω
  refine ⟨fun p ↦ H (p.1, Q p.2), ?_, ?_⟩
  · exact hH.comp (contDiff_fst.prodMk (hQ.comp contDiff_snd)).contDiffOn
      (fun _ h ↦ ⟨mem_univ _, h⟩)
  · intro T hT z f x y₀ hRead
    dsimp only
    let q : ChordInterval × ChordInterval := (stripParameter z.1, chordParameter z.2)
    let y := sectionGaugeMotion W forward 0 T q y₀
    have hPush : Q (sectionGaugeClock forward 0 T q, (f, x)) = incl y := by
      change JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W (sectionGaugeClock forward 0 T q) (readout (f, x)) = incl y
      exact (congrArg (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W (sectionGaugeClock forward 0 T q)) hRead).trans
        (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion_inclusion W _ _)
    have hEq : boundedHamiltonian Kplus Kminus bplus bminus c (compositionHChannels T z) =
        fun w ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian (z, w) :=
      funext (boundedHamiltonian_eq_translatedData Kplus Kminus bplus bminus c hT z)
    change H (compositionHChannels T z, Q (sectionGaugeClock forward 0 T q, (f, x))) = _
    rw [hPush]
    change mfderiv Model 𝓘(ℝ, Ambient) incl (fullAmbientNormalize (incl y))
      (form.hamiltonianVectorField
        (boundedHamiltonian Kplus Kminus bplus bminus c (compositionHChannels T z))
        (fullAmbientNormalize (incl y))) = _
    rw [fullAmbientNormalize_inclusion, hEq]

end «Ambient»
end JainFirst.Validation.CompositionBoundedHamiltonian

/--
info: 'JainFirst.Validation.CompositionBoundedHamiltonian.exists_compact_compositionHChannels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionBoundedHamiltonian.exists_compact_compositionHChannels

/--
info: 'JainFirst.Validation.CompositionBoundedHamiltonian.exists_fixedFullHamiltonianVector_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionBoundedHamiltonian.exists_fixedFullHamiltonianVector_readout
