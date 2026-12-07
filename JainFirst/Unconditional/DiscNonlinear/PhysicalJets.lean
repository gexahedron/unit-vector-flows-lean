module

public import JainFirst.Unconditional.DiscNonlinear.Scale
public import JainFirst.Unconditional.DiscResidual.Pointwise

/-!
# Uniform rescaled first jets of the actual physical marked-disc preglue

The source factor is exactly `DiscNonlinear.scaleFactor` applied to the same
oriented side coordinate. The map is the original marked disc transported by
its original Hamiltonian flow, and the target norm is the datum's own tame
metric. The time derivative is corrected by the original Hamiltonian vector
field, as in the actual Floer equation.

Compactness of the fixed disc's tangent image supplies the flow-transport
bound. Composing with the proved insertion estimate gives one constant before
the node and scale, also for the literal compactified native map. A finite
family of original attached discs has one common constant before all its
members and gluing parameters. No holomorphicity assumption is needed for
these first-jet estimates.

The nonlinear chart, uniform Sobolev bound, nonlinear remainder, right inverse
and correction remain separate constructions.
-/

@[expose] public noncomputable section

open Bundle Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- The derivative of the actual physical map with its original Hamiltonian
time contribution removed. -/
def physicalHorizontalDerivative (d : AttachedDisc x upper) (node ε : ℝ)
    (z h : ℝ × ℝ) : TangentSpace I (physicalMap d node ε z) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (physicalMap d node ε) z h -
    h.2 • chordVectorField A z.2 (physicalMap d node ε z)

/-- The corrected physical derivative is the literal differential of the
same disc followed by the same Hamiltonian flow. -/
theorem physicalHorizontalDerivative_eq_flowTransport (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (h : ℝ × ℝ) :
    physicalHorizontalDerivative d node ε z h =
      flowTransport A (sideTime upper) z.2
        ⟨d.disc (insertionPoint d node ε z),
          mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
            (insertionDeriv d node ε z h)⟩ := by
  unfold physicalHorizontalDerivative
  rw [mfderiv_physicalMap hω d node hε hz h, mfderiv_markedDiscMap d node hε hz h]
  change h.2 • chordVectorField A z.2 (physicalMap d node ε z) +
      flowTransport A (sideTime upper) z.2
        ⟨d.disc (insertionPoint d node ε z),
          mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
            (insertionDeriv d node ε z h)⟩ -
      h.2 • chordVectorField A z.2 (physicalMap d node ε z) = _
  abel

/-- One constant before the node and gluing scale controls the entire
Hamiltonian-corrected physical derivative in the explicitly rescaled source
frame and original tame target metric. -/
theorem exists_scaled_physicalHorizontalDerivative_bound (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ z ∈ Floer.openStrip, ∀ h : ℝ × ℝ,
        scaleFactor ε (sideCoordinate upper node z) *
          tameNorm A z.2 (physicalMap d node ε z)
            (physicalHorizontalDerivative d node ε z h) ≤ C * ‖h‖ := by
  obtain ⟨K, hK, hTransport⟩ := exists_disc_flowTransport_bound A hω
    (sideTime upper) d.disc.smooth
  obtain ⟨B, hB, hCoordinate⟩ := exists_scaleFactor_mul_fderiv_le
  refine ⟨Real.sqrt K * B, mul_nonneg (Real.sqrt_nonneg _) hB, ?_⟩
  intro node ε hε hε1 z hz h
  have hzc : z ∈ Floer.closedStrip := openStrip_subset_closedStrip hz
  let w := insertionPoint d node ε z
  let η := insertionDeriv d node ε z h
  let Y := flowTransport A (sideTime upper) z.2
    ⟨d.disc w, mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc w η⟩
  have hTsq : tameNorm A z.2 (physicalMap d node ε z) Y ^ 2 ≤ K * ‖η‖ ^ 2 := by
    rw [tameNorm_sq]
    exact hTransport w (insertionPoint_mem_closedDisc d node hε hzc) η z.2 hzc
  have hTarget : tameNorm A z.2 (physicalMap d node ε z) Y ≤ Real.sqrt K * ‖η‖ := by
    apply (sq_le_sq₀ (tameNorm_nonneg _ _ _ _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hK]
    exact hTsq
  have hDirection : scaleFactor ε (sideCoordinate upper node z) * ‖η‖ ≤ B * ‖h‖ := by
    have hη : ‖η‖ ≤ ‖fderiv ℝ (discCoordinate upper node ε) z‖ * ‖h‖ := by
      rw [show η = insertionDeriv d node ε z h from rfl, norm_insertionDeriv_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    calc
      scaleFactor ε (sideCoordinate upper node z) * ‖η‖
          ≤ scaleFactor ε (sideCoordinate upper node z) *
              (‖fderiv ℝ (discCoordinate upper node ε) z‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left hη (scaleFactor_pos hε _).le
      _ = (scaleFactor ε (sideCoordinate upper node z) *
            ‖fderiv ℝ (discCoordinate upper node ε) z‖) * ‖h‖ := by ring
      _ ≤ B * ‖h‖ := mul_le_mul_of_nonneg_right
        (hCoordinate upper node ε hε hε1 z hzc) (norm_nonneg _)
  rw [physicalHorizontalDerivative_eq_flowTransport hω d node hε hz h]
  change scaleFactor ε (sideCoordinate upper node z) *
    tameNorm A z.2 (physicalMap d node ε z) Y ≤ _
  calc
    scaleFactor ε (sideCoordinate upper node z) * tameNorm A z.2 (physicalMap d node ε z) Y
        ≤ scaleFactor ε (sideCoordinate upper node z) * (Real.sqrt K * ‖η‖) :=
      mul_le_mul_of_nonneg_left hTarget (scaleFactor_pos hε _).le
    _ = Real.sqrt K * (scaleFactor ε (sideCoordinate upper node z) * ‖η‖) := by ring
    _ ≤ Real.sqrt K * (B * ‖h‖) :=
      mul_le_mul_of_nonneg_left hDirection (Real.sqrt_nonneg _)
    _ = (Real.sqrt K * B) * ‖h‖ := by ring

/-- The two original physical first-jet components in the Floer equation,
with one common constant before the node and scale. -/
theorem exists_scaled_physical_firstJet_bound (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ z ∈ Floer.openStrip,
        scaleFactor ε (sideCoordinate upper node z) *
          tameNorm A z.2 (physicalMap d node ε z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (physicalMap d node ε) z (1, 0)) ≤ C ∧
        scaleFactor ε (sideCoordinate upper node z) *
          tameNorm A z.2 (physicalMap d node ε z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (physicalMap d node ε) z (0, 1) -
              chordVectorField A z.2 (physicalMap d node ε z)) ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_scaled_physicalHorizontalDerivative_bound hω d
  refine ⟨C, hC, fun node ε hε hε1 z hz ↦ ?_⟩
  constructor
  · simpa [physicalHorizontalDerivative] using hBound node ε hε hε1 z hz (1, 0)
  · simpa [physicalHorizontalDerivative] using hBound node ε hε hε1 z hz (0, 1)

/-- The same bounds belong to the literal published native compactified
preglue, including its original Hamiltonian time derivative. -/
theorem exists_scaled_compactified_firstJet_bound (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ z ∈ Floer.openStrip,
        scaleFactor ε (sideCoordinate upper node z) *
          tameNorm A z.2 (stripMap (compactifiedMap hω d node hε) z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (compactifiedMap hω d node hε)) z (1, 0)) ≤ C ∧
        scaleFactor ε (sideCoordinate upper node z) *
          tameNorm A z.2 (stripMap (compactifiedMap hω d node hε) z)
            (stripTimeDerivative A (compactifiedMap hω d node hε) z) ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_scaled_physical_firstJet_bound hω d
  refine ⟨C, hC, fun node ε hε hε1 z hz ↦ ?_⟩
  have hEq : stripMap (compactifiedMap hω d node hε) =ᶠ[𝓝 z] physicalMap d node ε :=
    Filter.mem_of_superset (closedStrip_mem_nhds hz)
      (fun p hp ↦ compactifiedMap_stripMap hω d node hε hp)
  have hMap := hEq.eq_of_nhds
  have hDer := hEq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
  simpa only [stripTimeDerivative, hMap, hDer] using hBound node ε hε hε1 z hz

/-- A finite family of actual attached discs has one common physical bound.
The original datum, full chord, side and disc of each member remain fixed;
there is no supplied estimate or reselected representative in the premise. -/
theorem exists_common_scaled_physicalHorizontalDerivative_bound
    (hω : form.IsNondegenerate) {ι : Type} [Finite ι]
    (data : ι → StripData form) (lower upperLabel : ι → Set M)
    (chord : ∀ i, HamiltonianChord (data i) (lower i) (upperLabel i))
    (side : ι → Bool) (disc : ∀ i, AttachedDisc (chord i) (side i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ z ∈ Floer.openStrip, ∀ h : ℝ × ℝ,
        scaleFactor ε (sideCoordinate (side i) node z) *
          tameNorm (data i) z.2 (physicalMap (disc i) node ε z)
            (physicalHorizontalDerivative (disc i) node ε z h) ≤ C * ‖h‖ := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  choose C hC hBound using fun i ↦ exists_scaled_physicalHorizontalDerivative_bound hω (disc i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), ?_⟩
  intro i node ε hε hε1 z hz h
  apply (hBound i node ε hε hε1 z hz h).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)) (norm_nonneg _)

end JainFirst.Unconditional.DiscNonlinear
