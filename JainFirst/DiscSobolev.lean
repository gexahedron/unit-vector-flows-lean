module

public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
public import TauCeti.LinearAlgebra.TotallyReal.Loop
public import TauCeti.Topology.Circle.Degree
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Planar
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The disc Cauchy–Riemann operator on Sobolev spaces

The domain is the weak-derivative graph over `Lᵖ` on the open unit disc. For `p > 2`, the
Morrey representative restricts to a bounded trace on the circle. Taking its values in a
family of real subspaces defines a closed real submodule. A bounded zeroth-order term is
compact from this domain to `Lᵖ` by Rellich compactness.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

/-- The open unit disc in the complex plane. -/
abbrev disc : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

/-- Lebesgue measure restricted to the open unit disc. -/
abbrev discMeasure : Measure ℂ := volume.restrict disc

variable {E : Type*} [NormedAddCommGroup E]

/-- The space of `p`-integrable fields on the disc. -/
abbrev DiscLp (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) := Lp E p discMeasure

section Sobolev

variable [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The vector-valued first-order Sobolev space on the disc with its graph norm. -/
abbrev DiscW1p (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  WeakDerivStep volume disc p (ContinuousLinearMap.id ℝ (DiscLp E p))

/-- Forget the weak derivative of a disc Sobolev field. -/
@[expose]
def valueL : DiscW1p E p →L[ℝ] DiscLp E p :=
  WeakDerivStep.prevL (mu := volume) (Omega := disc) (ContinuousLinearMap.id ℝ _)

/-- The weak real Fréchet derivative of a disc Sobolev field. -/
def derivativeL : DiscW1p E p →L[ℝ] DiscLp (ℂ →L[ℝ] E) p :=
  WeakDerivStep.weakFDerivL (mu := volume) (Omega := disc) (ContinuousLinearMap.id ℝ _)

/-- The two projections of the disc Sobolev space are related by weak differentiation. -/
theorem hasWeakFDerivOn (u : DiscW1p E p) :
    HasWeakFDerivOn volume disc (valueL u) (derivativeL u) := by
  simpa only [ContinuousLinearMap.id_apply, valueL, derivativeL, WeakDerivStep.prevL_apply,
    WeakDerivStep.weakFDerivL_apply] using
    WeakDerivStep.hasWeakFDerivOn_base_prev (ContinuousLinearMap.id ℝ (DiscLp E p)) u

/-- A field and its weak derivative in `Lᵖ` define an element of the disc Sobolev space. -/
def ofWeakFDeriv (f : DiscLp E p) (df : DiscLp (ℂ →L[ℝ] E) p)
    (h : HasWeakFDerivOn volume disc f df) : DiscW1p E p :=
  WeakDerivStep.mk (ContinuousLinearMap.id ℝ (DiscLp E p)) f df
    (by simpa only [ContinuousLinearMap.id_apply] using h)

/-- The value of the Sobolev element represented by a weakly differentiable field. -/
@[simp]
theorem valueL_ofWeakFDeriv (f : DiscLp E p) (df : DiscLp (ℂ →L[ℝ] E) p)
    (h : HasWeakFDerivOn volume disc f df) : valueL (ofWeakFDeriv f df h) = f := by
  rw [valueL, WeakDerivStep.prevL_apply, ofWeakFDeriv, WeakDerivStep.prev_mk]

/-- The derivative of the Sobolev element represented by a weakly differentiable field. -/
@[simp]
theorem derivativeL_ofWeakFDeriv (f : DiscLp E p) (df : DiscLp (ℂ →L[ℝ] E) p)
    (h : HasWeakFDerivOn volume disc f df) : derivativeL (ofWeakFDeriv f df h) = df := by
  rw [derivativeL, WeakDerivStep.weakFDerivL_apply, ofWeakFDeriv, WeakDerivStep.weakFDeriv_mk]

/-- The underlying `Lᵖ` class determines a Sobolev field. -/
theorem valueL_injective : Function.Injective (valueL (E := E) (p := p)) := by
  intro u v h
  rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prevL_apply] at h
  exact WeakDerivStep.ext h

/-- Classical or weakly differentiable representatives in `Lᵖ` give Sobolev fields with the
specified value and derivative. -/
theorem exists_of_hasWeakFDerivOn {f : ℂ → E} {df : ℂ → ℂ →L[ℝ] E}
    (hf : MemLp f p discMeasure) (hdf : MemLp df p discMeasure)
    (h : HasWeakFDerivOn volume disc f df) :
    ∃ u : DiscW1p E p, valueL u =ᵐ[discMeasure] f ∧ derivativeL u =ᵐ[discMeasure] df := by
  have hv := hf.coeFn_toLp
  have hd := hdf.coeFn_toLp
  let u := ofWeakFDeriv (hf.toLp f) (hdf.toLp df) (h.congr_ae hv.symm |>.congr_ae_deriv hd.symm)
  exact ⟨u, by simpa [u] using hv, by simpa [u] using hd⟩

/-- A `C¹` function on the plane gives a disc Sobolev field with its classical derivative. -/
theorem exists_of_contDiff {f : ℂ → E} (hf : ContDiff ℝ 1 f) :
    ∃ u : DiscW1p E p, valueL u =ᵐ[discMeasure] f ∧
      derivativeL u =ᵐ[discMeasure] fderiv ℝ f := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  have hm := disc.isOpen.measurableSet
  exact exists_of_hasWeakFDerivOn
    (hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact hK hm ball_subset_closedBall _)
    ((hf.continuous_fderiv one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact hK hm
      ball_subset_closedBall _)
    hf.contDiffOn.hasWeakFDerivOn_fderiv

section Trace

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private abbrev ClosedDisc := closedBall (0 : ℂ) 1

private def ballPoint {z : ℂ} (hz : z ∈ disc) : ClosedDisc :=
  ⟨z, ball_subset_closedBall hz⟩

private theorem exists_scalarRepresentative (hq : 2 < q) :
    ∃ S : TauCeti.W1p volume disc q →L[ℝ] C(ClosedDisc, ℝ),
      ∀ u, ∀ᵐ z ∂discMeasure, ∀ hz : z ∈ disc, S u (ballPoint hz) = TauCeti.W1p.value u z := by
  obtain ⟨T, hT⟩ := Wkp.exists_morreyEmbeddingL_complexBall (p := (q : ℝ≥0∞)) 0 1 0 hq
    (by simp) le_rfl
  let incl : ClosedDisc → closure (ball (0 : ℂ) 1) :=
    Set.inclusion (by rw [closure_ball 0 one_ne_zero])
  let forget : HolderSpace (1 - 2 / q) (closure (ball (0 : ℂ) 1)) ℝ →L[ℝ] C(ClosedDisc, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨fun z ↦ u (incl z), u.continuous.comp (continuous_inclusion _)⟩
        map_add' := fun u v ↦ ContinuousMap.ext fun z ↦ by simp
        map_smul' := fun r u ↦ ContinuousMap.ext fun z ↦ by simp }
      1 fun u ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
        exact fun z ↦ u.norm_apply_le (incl z)
  refine ⟨forget.comp T, fun u ↦ ae_restrict_of_ae ?_⟩
  filter_upwards [hT u] with z hz hz'
  change T u ⟨z, subset_closure hz'⟩ = TauCeti.W1p.value u z
  exact (hz hz').trans (congrArg (fun f : DiscLp ℝ q ↦ f z)
    (Wkp.value_one (mu := volume) (Omega := disc) (p := q) u))

variable [FiniteDimensional ℝ E]

private theorem exists_representative (hq : 2 < q) :
    ∃ R : DiscW1p E q →L[ℝ] C(ClosedDisc, E),
      ∀ u, ∀ᵐ z ∂discMeasure, ∀ hz : z ∈ disc, R u (ballPoint hz) = valueL u z := by
  obtain ⟨S, hS⟩ := exists_scalarRepresentative hq
  let b := Module.finBasis ℝ E
  let P := fun i ↦ WeakDerivStep.toW1pL (.id ℝ (DiscLp E q)) (b.coord i).toContinuousLinearMap
  let J := fun i ↦ ContinuousLinearMap.compLeftContinuous ℝ ClosedDisc
    (ContinuousLinearMap.toSpanSingleton ℝ (b i))
  have hJ (i) (f : C(ClosedDisc, ℝ)) (z : ClosedDisc) : J i f z = f z • b i := by
    simp [J, ContinuousLinearMap.compLeftContinuous_apply, AddMonoidHom.compLeftContinuous_apply]
  refine ⟨∑ i, (J i).comp (S.comp (P i)), fun u ↦ ?_⟩
  have hcoord (i) : ∀ᵐ z ∂discMeasure, ∀ hz : z ∈ disc,
      S (P i u) (ballPoint hz) = b.coord i (valueL u z) := by
    have h := (b.coord i).toContinuousLinearMap.coeFn_compLpL (valueL u)
    filter_upwards [hS (P i u), h] with z hz hproj hz'
    rw [hz hz']
    simpa only [P, WeakDerivStep.value_toW1pL, ContinuousLinearMap.id_apply,
      WeakDerivStep.prevL_apply, valueL, LinearMap.coe_toContinuousLinearMap'] using hproj
  filter_upwards [ae_all_iff.mpr hcoord] with z hz hz'
  rw [sum_apply, ContinuousMap.sum_apply]
  simpa only [ContinuousLinearMap.comp_apply, hJ, hz _ hz', Module.Basis.coord_apply] using
    b.sum_repr (valueL u z)

/-- The continuous Morrey representative of a Sobolev field on the closed unit disc. -/
def representativeL (hq : 2 < q) : DiscW1p E q →L[ℝ] C(closedBall (0 : ℂ) 1, E) :=
  (exists_representative hq).choose

/-- The continuous representative agrees with the `Lᵖ` field almost everywhere on the disc. -/
theorem representativeL_ae (hq : 2 < q) (u : DiscW1p E q) :
    ∀ᵐ z ∂discMeasure, ∀ hz : z ∈ disc,
      representativeL hq u ⟨z, ball_subset_closedBall hz⟩ = valueL u z :=
  (exists_representative hq).choose_spec u

/-- The Morrey representative, viewed as an ambient function, is continuous on the closed disc
and represents the value on the open disc. -/
theorem exists_continuousOn_representative (hq : 2 < q) (u : DiscW1p E q) :
    ∃ g : ℂ → E, ContinuousOn g (closedBall 0 1) ∧ valueL u =ᵐ[discMeasure] g ∧
      ∀ z : closedBall (0 : ℂ) 1, representativeL hq u z = g z := by
  classical
  refine ⟨fun w ↦ if hw : w ∈ ClosedDisc then representativeL hq u ⟨w, hw⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert (representativeL hq u).continuous using 1
    funext z
    exact dite_eq_left z.2
  · filter_upwards [representativeL_ae hq u, ae_restrict_mem disc.isOpen.measurableSet]
      with w hr hw
    simpa only [dite_eq_left (ball_subset_closedBall hw)] using (hr hw).symm
  · intro z
    simp only [dite_eq_left z.2]

/-- Continuous representatives agreeing with the `Lᵖ` field agree on the whole closed disc. -/
theorem representativeL_eq_of_ae_eq (hq : 2 < q) (u : DiscW1p E q) {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) (h : valueL u =ᵐ[discMeasure] f)
    (z : closedBall (0 : ℂ) 1) : representativeL hq u z = f z := by
  obtain ⟨g, hg, hga, hgr⟩ := exists_continuousOn_representative hq u
  have he := Measure.eqOn_open_of_ae_eq (hga.symm.trans h) isOpen_ball
    (hg.mono ball_subset_closedBall) (hf.mono ball_subset_closedBall)
  have hc : closedBall (0 : ℂ) 1 ⊆ closure (disc : Set ℂ) := by
    change closedBall 0 1 ⊆ closure (ball (0 : ℂ) 1)
    rw [closure_ball 0 one_ne_zero]
  exact (hgr z).trans (he.of_subset_closure hg hf ball_subset_closedBall hc z.2)

/-- A point of the unit circle as a point of the closed disc. -/
@[expose]
def circleInclusion (z : Circle) : closedBall (0 : ℂ) 1 := ⟨z, by simp⟩

/-- The real Sobolev submodule whose traces at `b t` lie in the planes `Λ t`. For a family
indexed by the unit circle, take `b = id`. -/
def boundarySubmodule {ι : Type*} (hq : 2 < q) (b : ι → Circle) (Λ : ι → Submodule ℝ E) :
    Submodule ℝ (DiscW1p E q) :=
  ⨅ t, (Λ t).comap (((ContinuousMap.evalCLM ℝ (circleInclusion (b t))).comp
    (representativeL hq)).toLinearMap)

/-- The boundary condition is pointwise for the continuous trace in the supercritical range. -/
@[simp]
theorem mem_boundarySubmodule {ι : Type*} (hq : 2 < q) (b : ι → Circle) (Λ : ι → Submodule ℝ E)
    {u : DiscW1p E q} :
    u ∈ boundarySubmodule hq b Λ ↔ ∀ t, representativeL hq u (circleInclusion (b t)) ∈ Λ t := by
  simp [boundarySubmodule]

/-- The pointwise trace conditions cut out a closed Sobolev subspace. -/
theorem isClosed_boundarySubmodule {ι : Type*} (hq : 2 < q) (b : ι → Circle)
    (Λ : ι → Submodule ℝ E) : IsClosed (boundarySubmodule hq b Λ : Set (DiscW1p E q)) := by
  rw [show (boundarySubmodule hq b Λ : Set (DiscW1p E q)) =
    ⋂ t, {u | representativeL hq u (circleInclusion (b t)) ∈ Λ t} by ext u; simp]
  exact isClosed_iInter fun t ↦ (Λ t).isClosed_of_finiteDimensional.preimage
    ((ContinuousMap.evalCLM ℝ (circleInclusion (b t))).comp (representativeL hq)).continuous

/-- A disc Sobolev space with a real trace condition is complete in the graph norm. -/
instance instCompleteSpaceBoundarySubmodule {ι : Type*} (hq : 2 < q) (b : ι → Circle)
    (Λ : ι → Submodule ℝ E) :
    CompleteSpace (boundarySubmodule hq b Λ) :=
  (isClosed_boundarySubmodule hq b Λ).completeSpace_coe

end Trace

/-- Rellich compactness of the inclusion of first-order disc Sobolev fields into `Lᵖ`. -/
theorem isCompactOperator_valueL [FiniteDimensional ℝ E] :
    IsCompactOperator (valueL (E := E) (p := p)) := by
  apply isCompactOperator_of_forall_isCompactOperator_compLpL_comp (𝕜 := ℝ)
  intro ℓ
  let P := WeakDerivStep.toW1pL (.id ℝ (DiscLp E p)) ℓ
  have he : (fun u : DiscW1p E p ↦ ℓ.compLpL p discMeasure (valueL u)) =
      fun u ↦ Wkp.lowerOrderL 0 (P u) := by
    funext u
    calc
      _ = TauCeti.W1p.value (P u) := by
        simpa only [P, valueL, ContinuousLinearMap.id_apply, WeakDerivStep.prevL_apply] using
          (WeakDerivStep.value_toW1pL (ContinuousLinearMap.id ℝ (DiscLp E p)) ℓ u).symm
      _ = Wkp.lowerOrder 0 (P u) := (Wkp.lowerOrder_zero (P u)).symm
      _ = Wkp.lowerOrderL 0 (P u) := (Wkp.lowerOrderL_apply 0 (P u)).symm
  change IsCompactOperator (fun u : DiscW1p E p ↦ ℓ.compLpL p discMeasure (valueL u))
  rw [he]
  exact (Wkp.isCompactOperator_lowerOrderL_complexBall (p := p) 0 1 0).comp_clm P

end Sobolev

section Operator

variable [NormedSpace ℂ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The normalized conjugate Wirtinger part, evaluated in the direction `1`. -/
def conjWirtingerPartL : (ℂ →L[ℝ] E) →L[ℝ] E :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ E (1 : ℂ) +
    I • ContinuousLinearMap.apply ℝ E I)

/-- The normalized weak Cauchy–Riemann operator to `Lᵖ` on the disc. -/
def dbarL : DiscW1p E p →L[ℝ] DiscLp E p :=
  (conjWirtingerPartL.compLpL p discMeasure).comp derivativeL

/-- The operator represents the distributional conjugate Wirtinger derivative. -/
theorem hasWeakConjWirtingerDerivOn (u : DiscW1p E p) :
    HasWeakConjWirtingerDerivOn volume disc (valueL u) (dbarL u) := by
  refine (hasWeakFDerivOn u).hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
  exact ((conjWirtingerPartL (E := E)).coeFn_compLpL (derivativeL u)).symm

end Operator

section Perturbation

variable [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type*} (hq : 2 < q) (b : ι → Circle) (Λ : ι → Submodule ℝ E)

/-- The disc Cauchy–Riemann operator restricted to a real trace condition. -/
@[expose]
def boundaryDbarL : boundarySubmodule hq b Λ →L[ℝ] DiscLp E q :=
  dbarL.comp (boundarySubmodule hq b Λ).subtypeL

/-- The weak disc Cauchy–Riemann operator on Tau Ceti's loops of totally real planes. -/
def loopDbarL (Λ : TotallyRealLoop E) :
    boundarySubmodule hq Circle.expLoop Λ →L[ℝ] DiscLp E q :=
  boundaryDbarL hq Circle.expLoop Λ

/-- The Cauchy–Riemann operator with an essentially bounded real-linear zeroth-order term. -/
def boundaryDbarAddL (A : DiscLp (E →L[ℝ] E) ∞) :
    boundarySubmodule hq b Λ →L[ℝ] DiscLp E q :=
  boundaryDbarL hq b Λ +
    (Lp.operatorMultiplication q A).comp (valueL.comp (boundarySubmodule hq b Λ).subtypeL)

/-- The perturbation adds the pointwise action of the zeroth-order coefficient almost everywhere. -/
theorem boundaryDbarAddL_ae (A : DiscLp (E →L[ℝ] E) ∞) (u : boundarySubmodule hq b Λ) :
    boundaryDbarAddL hq b Λ A u =ᵐ[discMeasure]
      fun z ↦ dbarL u.1 z + A z (valueL u.1 z) := by
  change ((dbarL u.1 + Lp.operatorMultiplication q A (valueL u.1) : DiscLp E q) : ℂ → E)
    =ᵐ[discMeasure] fun z ↦ dbarL u.1 z + A z (valueL u.1 z)
  filter_upwards [Lp.coeFn_add (dbarL u.1) (Lp.operatorMultiplication q A (valueL u.1)),
    Lp.operatorMultiplication_ae A (valueL u.1)] with z hz hz'
  simpa only [Pi.add_apply, hz'] using hz

set_option synthInstance.maxHeartbeats 100000 in
/-- A bounded zeroth-order perturbation of a Fredholm disc operator is Fredholm with the
same index. -/
theorem isFredholm_index_boundaryDbarAddL (A : DiscLp (E →L[ℝ] E) ∞)
    (h : (boundaryDbarL hq b Λ).IsFredholm) :
    (boundaryDbarAddL hq b Λ A).IsFredholm ∧
      (boundaryDbarAddL hq b Λ A).index = (boundaryDbarL hq b Λ).index := by
  let K : boundarySubmodule hq b Λ →L[ℝ] DiscLp E q :=
    (Lp.operatorMultiplication q A).comp (valueL.comp (boundarySubmodule hq b Λ).subtypeL)
  have hK : IsCompactOperator K :=
    (isCompactOperator_valueL.comp_clm (boundarySubmodule hq b Λ).subtypeL).clm_comp
      (Lp.operatorMultiplication q A)
  change (boundaryDbarL hq b Λ + K).IsFredholm ∧
    (boundaryDbarL hq b Λ + K).index = (boundaryDbarL hq b Λ).index
  exact ⟨ContinuousLinearMap.IsFredholm.add_of_isCompactOperator
      (T := boundaryDbarL hq b Λ) (C := K) h hK,
    ContinuousLinearMap.index_add_of_isCompactOperator (T := boundaryDbarL hq b Λ) (C := K) h hK⟩

end Perturbation

end JainFirst.DiscSobolev
