module

public import JainFirst.Floer.UnperturbedChords
public import JainFirst.Floer.DiscPotential
public import JainFirst.StripCompactnessHamiltonianEnds
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.Strip

/-!
# The constant main component of the disc-bubble stratum

For a compact monotone target, including `(S²)^N`, and zero-Hamiltonian strip
data, stationary strips are constant at an actual intersection point. This
generalizes the existing `Native.Slice` argument to arbitrary targets; compactness
and transversality are not needed for these particular conclusions.

The labelled configurations consisting of that stationary main strip and a
Maslov-two disc on either boundary are equivalent to the sum of the two actual
one-point evaluation fibres. Their unsigned weighted sum is the sum of the two
disc potentials, hence gives the intended scalar in characteristic two once a
multiplicity-one identification with the actual moduli ends is established.

This is a classification and coefficient theorem for nodal configurations, not
a disc-bubble smoothing theorem. A gluing collar, evaluation regularity of the
geometric disc operator, and identification with Gromov ends remain open. There
are no Morse or pearl choices, artificial counted subsets, or count adjustments.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Native.Gluing

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : Floer.StripData form) {L₀ L₁ : Set M}
  (hD : ∀ t x, D.hamiltonian (t, x) = 0)

open Floer

/-- The actual zero-Hamiltonian chord at an intersection point. -/
@[expose] def constantChord (p : ↥(L₀ ∩ L₁)) : HamiltonianChord D L₀ L₁ :=
  ⟨ContinuousMap.const _ p.val, p.property.1, p.property.2,
    contMDiff_const.contMDiffOn, by
      intro t _
      rw [show (fun x ↦ D.hamiltonian (t, x)) = fun _ ↦ 0 from funext (hD t),
        SmoothTwoForm.hamiltonianVectorField_const]
      change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ p.val) t (1 : ℝ) = 0
      rw [mfderiv_const]
      rfl⟩

include hD in
/-- Every chord is the constant path at its initial point when its Hamiltonian is zero. -/
theorem chord_constant_of_zeroHamiltonian (x : HamiltonianChord D L₀ L₁)
    (r : ChordInterval) : x.val r = x.val chordStart := by
  let f : ℝ → M := x.val ∘ chordParameter
  have hzero (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : mfderiv 𝓘(ℝ) I f s = 0 := by
    have h := x.property.2.2.2 s hs
    rw [show (fun y ↦ D.hamiltonian (s, y)) = fun _ ↦ 0 from funext (hD s),
      SmoothTwoForm.hamiltonianVectorField_const] at h
    exact ContinuousLinearMap.ext_ring h
  have hcont : Continuous f := x.val.continuous.comp continuous_projIcc
  have hc : Ioo (0 : ℝ) 1 ⊆ {s | f s = f (1 / 2)} := by
    intro s hs
    exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      ((x.property.2.2.1.mdifferentiableOn (by simp)).mono Ioo_subset_Icc_self)
      isOpen_Ioo (convex_Ioo _ _).isPreconnected hzero hs (by norm_num)
  have hall := (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hc
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
  have hr := hall r.property
  have hz := hall (show (0 : ℝ) ∈ Icc 0 1 by simp)
  have hr' : chordParameter (r : ℝ) = r := projIcc_of_mem zero_le_one r.property
  have hz' : chordParameter 0 = chordStart := by ext; simp [chordParameter]
  simpa only [f, comp_apply, hr', hz'] using hr.trans hz.symm

omit [T2Space M] in
private theorem stripMap_constant (p : M) :
    stripMap (ContinuousMap.const (ChordInterval × ChordInterval) p) = fun _ ↦ p := rfl

omit [T2Space M] in
private theorem constant_density_zero (p : M) :
    stripDensity D (ContinuousMap.const (ChordInterval × ChordInterval) p) =
      fun _ ↦ 0 := by
  funext z
  rw [stripDensity, stripMap_constant, mfderiv_const]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- The actual constant strip at a corner, with both chords specified. -/
@[expose] def constantStrip (p : ↥(L₀ ∩ L₁)) :
    Strip D (constantChord D hD p) (constantChord D hD p) where
  map := ContinuousMap.const _ p.val
  atOutput _ := rfl
  atInput _ := rfl
  atLower _ := p.property.1
  atUpper _ := p.property.2
  smooth := by
    rw [stripMap_constant]
    exact contMDiff_const.contMDiffOn
  equation := by
    intro z _
    simp only [stripTimeDerivative]
    rw [stripMap_constant,
      show (fun y ↦ D.hamiltonian (z.2, y)) = fun _ ↦ 0 from funext (hD z.2),
      SmoothTwoForm.hamiltonianVectorField_const]
    simp [mfderiv_const]
  finiteEnergy := by
    rw [constant_density_zero]
    exact integrableOn_zero

omit [T2Space M] in
/-- The constant main strip has exactly zero geometric energy. -/
@[simp] theorem constantStrip_energy (p : ↥(L₀ ∩ L₁)) : (constantStrip D hD p).energy = 0 := by
  change ∫ z in openStrip,
    stripDensity D (ContinuousMap.const (ChordInterval × ChordInterval) p.val) z = 0
  rw [constant_density_zero]
  simp

omit [T2Space M] in
/-- A constant main component is stationary, so it is not a nonstationary strip orbit. -/
theorem constantStrip_not_nonstationary (p : ↥(L₀ ∩ L₁)) :
    ¬(constantStrip D hD p).Nonstationary := by
  rintro ⟨s, s', r, h⟩
  exact h rfl

private theorem continuous_stripParameter : Continuous stripParameter := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
  exact (continuous_const.add (continuous_id.div
    (continuous_const.add (continuous_id.pow 2)).sqrt
    (fun s ↦ ne_of_gt (Real.sqrt_pos.2
      (show 0 < 1 + s ^ 2 by linarith [sq_nonneg s]))))).div_const 2

private theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

include hD in
/-- Stationarity identifies the map on the entire compactified square, including its ends. -/
theorem stationary_strip_map {input output : HamiltonianChord D L₀ L₁}
    (u : Strip D input output) (hu : ¬u.Nonstationary) :
    u.map = ContinuousMap.const _ (output.val chordStart) := by
  have hs (s : ℝ) : u.map.curry (stripParameter s) = u.map.curry (stripParameter 0) := by
    apply ContinuousMap.ext
    intro r
    by_contra h
    exact hu ⟨s, 0, r, h⟩
  have he : (u.map.curry : ChordInterval → C(ChordInterval, M)) =
      fun _ ↦ u.map.curry (stripParameter 0) :=
    denseRange_stripParameter.equalizer u.map.curry.continuous continuous_const (funext hs)
  apply ContinuousMap.ext
  rintro ⟨s, r⟩
  have hs' := congrArg (fun f : ChordInterval → C(ChordInterval, M) ↦ f s r) he
  have h₀ := congrArg (fun f : ChordInterval → C(ChordInterval, M) ↦ f chordStart r) he
  change u.map (s, r) = u.map (stripParameter 0, r) at hs'
  change u.map (chordStart, r) = u.map (stripParameter 0, r) at h₀
  rw [u.atOutput] at h₀
  exact hs'.trans (h₀.symm.trans (chord_constant_of_zeroHamiltonian D hD output r))

include hD in
/-- A stationary zero-Hamiltonian strip cannot connect distinct generators. -/
theorem stationary_strip_endpoints {input output : HamiltonianChord D L₀ L₁}
    (u : Strip D input output) (hu : ¬u.Nonstationary) : input = output := by
  have hm := stationary_strip_map D hD u hu
  apply Subtype.ext
  apply ContinuousMap.ext
  intro r
  have h := congrArg (fun m : C(ChordInterval × ChordInterval, M) ↦
    m (chordFinish, r)) hm
  exact (u.atInput r).symm.trans
    (h.trans (chord_constant_of_zeroHamiltonian D hD output r).symm)

/-- The main component at a prescribed corner is unique among stationary strips. -/
theorem stationary_strip_unique (p : ↥(L₀ ∩ L₁))
    (u : Strip D (constantChord D hD p) (constantChord D hD p))
    (hu : ¬u.Nonstationary) : u = constantStrip D hD p := by
  have hm : u.map = (constantStrip D hD p).map := stationary_strip_map D hD u hu
  have hext (a b : Strip D (constantChord D hD p) (constantChord D hD p))
      (h : a.map = b.map) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact hext u (constantStrip D hD p) hm

/-- The same uniqueness holds for every zero-energy strip at the corner. -/
theorem zeroEnergy_strip_unique (p : ↥(L₀ ∩ L₁))
    (u : Strip D (constantChord D hD p) (constantChord D hD p))
    (hu : u.energy = 0) : u = constantStrip D hD p :=
  stationary_strip_unique D hD p u (u.not_nonstationary_of_energy_eq_zero hu)

/-- The actual possible stationary main components at a corner. -/
abbrev StationaryAt (p : ↥(L₀ ∩ L₁)) :=
  {u : Strip D (constantChord D hD p) (constantChord D hD p) // ¬u.Nonstationary}

/-- Retaining the unique constant main strip does not change any decoration fibre. -/
@[expose] def stationaryDecorationEquiv (p : ↥(L₀ ∩ L₁)) (A : Type*) :
    StationaryAt D hD p × A ≃ A where
  toFun := Prod.snd
  invFun a := (⟨constantStrip D hD p, constantStrip_not_nonstationary D hD p⟩, a)
  left_inv := by
    rintro ⟨u, a⟩
    exact Prod.ext (Subtype.ext (stationary_strip_unique D hD p u.val u.property).symm) rfl
  right_inv _ := rfl

/-- Both labelled Maslov-two disc fibres attached to the actual stationary main strip. -/
abbrev ConstantStripDiscFiber (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ) :=
  StationaryAt D hD p ×
    (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩ ⊕
      MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)

/-- The constant main component contributes multiplicity one to nodal configurations.
This is not yet a multiplicity statement for ends of the smoothed moduli space. -/
@[expose] def constantStripDiscFiberEquiv
    (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ) :
    ConstantStripDiscFiber D hD p J μ₀ μ₁ ≃
      (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩ ⊕
        MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩) :=
  stationaryDecorationEquiv D hD p _

/-- The number of labelled nodal configurations is exactly the sum of the two
actual evaluation-fibre cardinalities whenever those fibres are finite. -/
theorem card_constantStripDiscFiber (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ)
    [Finite (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩)]
    [Finite (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)] :
    Nat.card (ConstantStripDiscFiber D hD p J μ₀ μ₁) =
      Nat.card (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩) +
        Nat.card (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩) := by
  rw [Nat.card_congr (constantStripDiscFiberEquiv D hD p J μ₀ μ₁), Nat.card_sum]

/-- Arbitrary coefficient functions on the two actual evaluation fibres sum with
no extra factor from the constant main strip. In particular the coefficients can
lie in a Laurent or completed probe ring; no field hypothesis is needed. -/
theorem weighted_constantStripDiscFiber {R : Type*} [AddCommMonoid R]
    (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ)
    (w₀ : MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩ → R)
    (w₁ : MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩ → R)
    [Finite (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩)]
    [Finite (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)] :
    letI : Finite (ConstantStripDiscFiber D hD p J μ₀ μ₁) :=
      Finite.of_equiv _ (constantStripDiscFiberEquiv D hD p J μ₀ μ₁).symm
    letI := Fintype.ofFinite (ConstantStripDiscFiber D hD p J μ₀ μ₁)
    letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩)
    letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)
    (∑ b : ConstantStripDiscFiber D hD p J μ₀ μ₁, Sum.elim w₀ w₁ b.2) =
      (∑ a, w₀ a) + ∑ a, w₁ a := by
  classical
  let A := MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩
  let B := MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let : Finite (ConstantStripDiscFiber D hD p J μ₀ μ₁) :=
    Finite.of_equiv _ (constantStripDiscFiberEquiv D hD p J μ₀ μ₁).symm
  let := Fintype.ofFinite (ConstantStripDiscFiber D hD p J μ₀ μ₁)
  calc
    _ = ∑ b : A ⊕ B, Sum.elim w₀ w₁ b :=
      Fintype.sum_equiv (constantStripDiscFiberEquiv D hD p J μ₀ μ₁) _ _ (fun _ ↦ rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      rfl

section Coefficients

variable {k : Type} [Field k]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}

/-- The weight of the actual attached disc, with its boundary label retained. -/
@[expose] def constantStripDiscWeight
    (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ)
    (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (b : ConstantStripDiscFiber D hD p J μ₀ μ₁) : k :=
  Sum.elim (fun u ↦ (↑(Additive.toMul (β₀.evaluate u.1.val) : kˣ) : k))
    (fun u ↦ (↑(Additive.toMul (β₁.evaluate u.1.val) : kˣ) : k)) b.2

/-- The unsigned weighted count of all nodal constant-strip/disc configurations.
It uses the actual finite evaluation fibres and includes the actual main strip. -/
@[expose] def constantStripBubblePotential
    (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ)
    (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    [Finite (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩)]
    [Finite (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)] : k :=
  letI : Finite (ConstantStripDiscFiber D hD p J μ₀ μ₁) :=
    Finite.of_equiv _ (constantStripDiscFiberEquiv D hD p J μ₀ μ₁).symm
  letI := Fintype.ofFinite (ConstantStripDiscFiber D hD p J μ₀ μ₁)
  ∑ b, constantStripDiscWeight D hD p J μ₀ μ₁ β₀ β₁ b

/-- The complete nodal constant-strip/disc count is the sum of the two endpoint
potentials. Converting this into a coefficient of `δ²` still needs gluing and
the exhaustive boundary identification for the one-dimensional moduli space. -/
theorem constantStripBubblePotential_eq_sum
    (p : ↥(L₀ ∩ L₁)) (J : SmoothAlmostComplexStructure I M)
    (μ₀ : DiscClass L₀ → ℤ) (μ₁ : DiscClass L₁ → ℤ)
    (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    [Finite (MaslovTwoEvaluationFiber J μ₀ ⟨p.val, p.property.1⟩)]
    [Finite (MaslovTwoEvaluationFiber J μ₁ ⟨p.val, p.property.2⟩)] :
    constantStripBubblePotential D hD p J μ₀ μ₁ β₀ β₁ =
      discPotential J β₀ μ₀ ⟨p.val, p.property.1⟩ +
        discPotential J β₁ μ₁ ⟨p.val, p.property.2⟩ := by
  exact weighted_constantStripDiscFiber (R := k) D hD p J μ₀ μ₁
    (fun u ↦ (↑(Additive.toMul (β₀.evaluate u.1.val) : kˣ) : k))
    (fun u ↦ (↑(Additive.toMul (β₁.evaluate u.1.val) : kˣ) : k))

end Coefficients

end JainFirst.Native.Gluing
