module

public import JainFirst.StripCompactnessHamiltonianEnds
public import JainFirst.Pairwise.TrinePrescribedArcs
import all JainFirst.StripCompactnessMonotonePeriods

/-!
# Native strip energy and the Hamiltonian end correction

The continuous compactification already supplied by a native strip determines
the limits of its Hamiltonian edge integrals. Combining these limits with the
finite-rectangle identity gives an improper symplectic-area limit, with no
decay estimates at the ends. For the canonical trine endpoints the correction
is exactly `2 * ε`.

The limit proved here is an integral of the actual strip map. Identifying it
with the area of its relative homology class, and comparing the resulting
relative Maslov index with a Fredholm index, are separate statements.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

variable [FiniteDimensional ℝ E]

/-- Every interior rectangular exhaustion has the same symplectic-area limit.
Only the native finite energy and continuous compactification are used at the
ends; the target complex structure may depend on time. -/
theorem Strip.tendsto_integral_symplecticArea_rectangles
    (hω : form.IsNondegenerate) (u : Strip D input output)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      stripSymplecticAreaDensity form (stripMap u.map) z) atTop
      (𝓝 (u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral))) := by
  have hE := u.tendsto_integral_density_rectangles ha hb hc hd hcpos hdlt
  have hH := (u.tendsto_hamiltonian_integral_atInput hb hc hd).sub
    (u.tendsto_hamiltonian_integral_atOutput ha hc hd)
  apply (hE.sub hH).congr'
  filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ)),
    hb.eventually (eventually_ge_atTop (0 : ℝ)),
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hd.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with n han hbn hcn hdn
  exact sub_eq_of_eq_add
    (u.integral_density_eq_area_add_hamiltonian_boundary hω
      (han.trans hbn) (hcpos n) (hcn.le.trans hdn.le) (hdlt n))

/-- For two actual strips with the same ends, the Hamiltonian corrections
cancel. The limiting difference of their symplectic areas is their energy
difference. -/
theorem Strip.tendsto_integral_symplecticArea_difference_rectangles
    (hω : form.IsNondegenerate) (u v : Strip D input output)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦
      (∫ z in Icc (a n, c n) (b n, d n),
        stripSymplecticAreaDensity form (stripMap u.map) z) -
      ∫ z in Icc (a n, c n) (b n, d n),
        stripSymplecticAreaDensity form (stripMap v.map) z) atTop
      (𝓝 (u.energy - v.energy)) := by
  have h := (u.tendsto_integral_symplecticArea_rectangles hω ha hb hc hd hcpos hdlt).sub
    (v.tendsto_integral_symplecticArea_rectangles hω ha hb hc hd hcpos hdlt)
  simpa only [sub_sub_sub_cancel_right] using h

end JainFirst.Floer

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative

set_option backward.isDefEq.respectTransparency false

/-- Along either clean circle the native Hamiltonian is `-ε cos q`. -/
theorem globalHamiltonian_axisPoint (other : Bool) (ε q : ℝ) :
    globalHamiltonian ε (circleMap other (axisPoint q)) = -ε * Real.cos q := by
  have hfirst : sphereCoordinate 2 (ambientMap (axisPoint q)).1 = 0 := by
    simp [sphereCoordinate, ambientMap, SphereCylinder.nativeAnglePoint_coe,
      SphereCylinder.angleVector, firstAngle, coordinates_apply, axisPoint]
  have hbase : globalHamiltonian ε (ambientMap (axisPoint q)) = -ε * Real.cos q := by
    rw [globalHamiltonian, hfirst, heightBump_eq_one (by norm_num), one_mul,
      ambientHamiltonian_ambientMap]
    simp [nativeBalancedHamiltonian, axisPoint]
  cases other
  · exact hbase
  · exact (globalHamiltonian_swapLast ε (ambientMap (axisPoint q))).trans hbase

/-- The two canonical endpoints have Hamiltonian values `ε` and `-ε`. -/
theorem globalHamiltonian_globalArcEndPoint (other input : Bool) (ε : ℝ) :
    globalHamiltonian ε (globalArcEndPoint other input) = if input then ε else -ε := by
  rw [globalArcEndPoint, globalHamiltonian_axisPoint]
  cases input <;> simp [endAngle, arcEnd]

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)

/-- The Hamiltonian time integral of a canonical trine chord. -/
theorem prescribedArcChord_hamiltonianIntegral (other input : Bool) :
    (prescribedArcChord D ε hH other input).hamiltonianIntegral =
      if input then ε else -ε := by
  simp [HamiltonianChord.hamiltonianIntegral, prescribedArcChord_apply, hH,
    globalHamiltonian_globalArcEndPoint]

/-- The native energy correction for every ordered pair of the four canonical
chords. The circle labels do not enter the endpoint Hamiltonian values. -/
theorem prescribedStrip_tendsto_integral_symplecticArea_any_ends
    (otherIn input otherOut output : Bool)
    (u : Strip D (prescribedArcChord D ε hH otherIn input)
      (prescribedArcChord D ε hH otherOut output))
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      stripSymplecticAreaDensity trineProductForm (stripMap u.map) z) atTop
      (𝓝 (u.energy - ((if input then ε else -ε) - (if output then ε else -ε)))) := by
  simpa only [prescribedArcChord_hamiltonianIntegral] using
    u.tendsto_integral_symplecticArea_rectangles ambientForm_nondegenerate
      ha hb hc hd hcpos hdlt

/-- For actual strips between the canonical same-circle endpoints, the
improper symplectic area is the geometric energy minus `2 * ε`. This assertion
does not assume confinement, an index, or a prescribed complex structure. -/
theorem prescribedStrip_tendsto_integral_symplecticArea (other : Bool)
    (u : Strip D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false))
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      stripSymplecticAreaDensity trineProductForm (stripMap u.map) z)
      atTop (𝓝 (u.energy - 2 * ε)) := by
  simpa only [prescribedArcChord_hamiltonianIntegral, Bool.true_eq, ↓reduceIte,
    Bool.false_eq_true, sub_neg_eq_add, ← two_mul] using
    u.tendsto_integral_symplecticArea_rectangles ambientForm_nondegenerate
      ha hb hc hd hcpos hdlt

end JainFirst.Pairwise.TrineAmbient
