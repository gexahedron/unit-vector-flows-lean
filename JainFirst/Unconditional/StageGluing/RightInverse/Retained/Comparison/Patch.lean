module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Coefficients
public import JainFirst.Native.StripAnalysis.StripExteriorSpliceWeight

/-!
# Package B, part 4: an exterior patch comparison from a constant alignment

* `exteriorDefect_ae`: if a constant isometry-bounded fibre map `B` conjugates the coefficient
  symbol `A` exactly into the translated model coefficient `L` on a set `S` of one sign of `s`, then
  the symbol defect of the smooth weight transition against the directional model is at most
  `δ / s²` there (`norm_exteriorSpliceWeight_commutator_le`).
* `exterior_facts`: the trace-plane correspondence and the exact coefficient conjugation for a
  coefficient section whose axes equal the model axes only propositionally (`a' = a`, as for the
  retained restored preglue, `UniformlyFramed`).
* `patchComparisonOfAlign`: a `PatchComparison` from a family of isometric alignments `e R`, the
  plane correspondence on the patch and the defect bound: constant maps `toWhole R = (e R)⁻¹`,
  `fromWhole R = e R`, bounds `1, 0, 1, 0`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames)
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The weight defect -/

/-- **Exterior defect.** Exact conjugation by a constant map `B` with `‖B‖ ≤ 1` on a set where `s`
has one sign leaves only the smooth-weight transition against its directional limit:
`‖Ã(z) ∘ jet(B) - B ∘ L_a(z + (c,0))‖ ≤ δ / s²`. -/
theorem exteriorDefect_ae {E : Type} [Fintype E]
    (A L : Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (B : (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hB : ‖B‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (c a : ℝ) (S : Set (ℝ × ℝ))
    (hsign : ∀ z ∈ S, z.1 ≠ 0 ∧ (if 0 ≤ z.1 then δ else -δ) = a)
    (hFrames : ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ S →
      ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
          (Dart E → EuclideanSpace ℝ (Fin 2)),
        A z (B j.1, B j.2.1, B j.2.2) = B (L (z + (c, 0)) j)) :
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ S →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField (fun _ ↦ B) z) -
        B.comp (stripDirectionalSymbol L a (z + (c, 0)))‖ ≤ δ / |z.1| ^ 2 := by
  have hN := (measurePreserving_nativeStripShift c).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae L a)
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ, hN, hFrames] with z hA hL hF hz
  obtain ⟨hz0, ha⟩ := hsign z hz
  have h := norm_exteriorSpliceWeight_commutator_le z B (stripSmoothWeightSpliceSymbol A δ z) (A z)
    (stripDirectionalSymbol L a (z + (c, 0))) (L (z + (c, 0))) hδ hz0 (hF hz) hA
    (fun j ↦ by rw [ha]; exact hL j)
  refine h.trans ?_
  exact mul_le_of_le_one_right (by positivity) hB

/-! ## Planes and conjugation with propositionally equal axes -/

/-- **Exterior facts.** For a coefficient section of a core `m` with axes `a'` and a completed
physical section of `u` with axes `a = a'`, shifted on `Ω`: the trace planes correspond and the
coefficient symbols are exactly conjugate over an open subregion. -/
theorem exterior_facts {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a' a : Dart E → Vec3} (hax : a' = a)
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    {m : MixedStageCompatibleCoreMap G stage} {T : StripProductTransport (m.straightened a')}
    {δ : ℝ} (CS : CoefficientSection G φ a' m T A δ)
    {i o : mixedStageChord G A stage} {u : Strip A i o} (C : CompletedPhysicalSection G φ a u δ)
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ShiftedOn T C.frame Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {Ω' : Set ℝ} (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω) :
    (∀ s ∈ Ω, ∀ (side : Bool) (x : Dart E → EuclideanSpace ℝ (Fin 2)),
      x ∈ C.planes side (s + c) ↔
        (h.align s₀).symm x ∈ mixedStageCompatibleCoreSpatialPlanes G φ a' m T side s) ∧
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z.1 ∈ Ω' →
      ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
          (Dart E → EuclideanSpace ℝ (Fin 2)),
        CS.tube.spatialCentreJetCoefficient CS.background CS.domain CS.domain_open
            (mixedStageCompatibleCoreSpatialPrincipal G φ a' m A.complexStructure)
            (mixedStageCompatibleCoreSpatialZerothResidual G φ a' m A.complexStructure)
            CS.principal_smooth CS.residual_smooth z
            ((h.align s₀).symm j.1, (h.align s₀).symm j.2.1, (h.align s₀).symm j.2.2) =
          (h.align s₀).symm (sectionCoefficient C (z + (c, 0)) j) := by
  subst hax
  exact ⟨fun s hs side x ↦ h.planes_iff φ hs₀ hs side x,
    coefficient_conj_ae hH CS C h hs₀ hΩ' hsub⟩

/-! ## The patch comparison from a constant alignment -/

/-- **Patch comparison from constant isometric alignments.** -/
def patchComparisonOfAlign {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v)
    (X : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (A₀ : Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (i : Fin 3)
    (e : ∀ R : ℝ, W.frames.start ≤ R →
      (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hnorm : ∀ (R : ℝ) (hR : W.frames.start ≤ R) (x : Dart E → EuclideanSpace ℝ (Fin 2)),
      ‖e R hR x‖ = ‖x‖)
    (hplanes : ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R, ∀ (side : Bool) (s : ℝ),
      (s, if side then (1 : ℝ) else 0) ∈ spatialSpliceFramePatch R i →
      ∀ x : Dart E → EuclideanSpace ℝ (Fin 2),
        x ∈ shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) side s ↔
          (e R hR).symm x ∈ restoredPlanes (W.restored R hR) side s)
    (hdefect : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
        ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hR)) δ z).comp
            (stripFibreJetField (fun _ ↦ ((e R hR).symm :
              (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))) z) -
          ((e R hR).symm :
              (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))).comp
            (A₀ (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε) :
    PatchComparison W X A₀ i where
  toWhole R := if h : W.frames.start ≤ R then fun _ ↦ ((e R h).symm :
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    else fun _ ↦ 0
  fromWhole R := if h : W.frames.start ≤ R then fun _ ↦ ((e R h :
    (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    else fun _ ↦ 0
  bound₀ := 1
  bound₁ := 0
  bound₂ := 1
  bound₃ := 0
  bound₀_nonneg := zero_le_one
  bound₁_nonneg := le_rfl
  bound₂_nonneg := zero_le_one
  bound₃_nonneg := le_rfl
  eventually := by
    filter_upwards [hplanes] with R hP hR
    simp only [dite_eq_left hR]
    have hn₀ : ‖((e R hR).symm :
        (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        change ‖(e R hR).symm x‖ ≤ ‖x‖
        conv_rhs => rw [← (e R hR).apply_symm_apply x]
        rw [hnorm R hR]
    have hn₂ : ‖((e R hR :
        (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :
        (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        exact (hnorm R hR x).le
    refine ⟨contDiffOn_const, contDiffOn_const, fun s ↦ ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩,
      fun s ↦ ⟨fun hs y hy ↦ ?_, fun hs y hy ↦ ?_⟩, fun z _ x ↦ ?_, fun z _ ↦ ?_⟩
    · exact (hP hR false s hs x).1 hx
    · exact (hP hR true s hs x).1 hx
    · refine (hP hR false s hs (e R hR y)).2 ?_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hy
    · refine (hP hR true s hs (e R hR y)).2 ?_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hy
    · exact (e R hR).symm_apply_apply x
    · refine ⟨hn₀, ?_, hn₂, ?_⟩
      · rw [fderiv_const_apply]
        exact le_of_eq ContinuousLinearMap.opNorm_zero
      · rw [fderiv_const_apply]
        exact le_of_eq ContinuousLinearMap.opNorm_zero
  defect := by
    intro ε hε
    filter_upwards [hdefect ε hε] with R hD hR
    simp only [dite_eq_left hR]
    exact hD hR

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
