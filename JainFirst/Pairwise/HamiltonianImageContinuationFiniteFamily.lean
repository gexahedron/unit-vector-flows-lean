module

public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteDirections
public import JainFirst.Floer.ContinuationCurvature
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Genuine finite parameter slices through native continuation data

The finite cokernel directions are simultaneously realized by one jointly
smooth family of actual Hamiltonians. Its member functions preserve the
cylindrical ends, and at a fixed strip its weighted nonlinear residual change
is exactly a continuous linear map of the real parameters.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {W : Set ℂ} {n : ℕ}

omit [IsManifold I ∞ M] in
/-- The actual joint parameter, source and target function of the perturbation. -/
theorem contMDiff_finiteHamiltonianCombination (K : Fin n → ContinuationHamiltonianOver I M W) :
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod ((S).prod I)) 𝓘(ℝ) ∞
      (fun a : (Fin n → ℝ) × ((ℝ × ℝ) × M) ↦ ∑ i, a.1 i • (K i).val a.2) := by
  apply contMDiff_finsetSum
  intro i _
  exact (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contMDiff).comp
    contMDiff_fst).smul ((K i).val.contMDiff.comp contMDiff_snd)

omit [IsManifold I ∞ M] in
/-- The actual finite real parameter family lives in the very same supported
Hamiltonian class; all parameters share one compact support bound. -/
def finiteHamiltonianCombination (K : Fin n → ContinuationHamiltonianOver I M W)
    (c : Fin n → ℝ) : ContinuationHamiltonianOver I M W := by
  let L : ContinuationHamiltonian I M := ⟨fun p ↦ ∑ i, c i • (K i).val p, by
    exact (contMDiff_finiteHamiltonianCombination K).comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hsupp : tsupport (L : (ℝ × ℝ) × M → ℝ) ⊆ ⋃ i, tsupport ((K i).val : (ℝ × ℝ) × M → ℝ) := by
    apply closure_minimal ?_ (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _)
    intro p hp
    change (∑ i, c i • (K i).val p) ≠ 0 at hp
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact mem_iUnion.2 ⟨i, subset_tsupport _ (fun h ↦ hi (by simp [h]))⟩
  exact ⟨L, (isCompact_iUnion fun i ↦ (K i).property.1).of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (iUnion_subset fun i ↦ (K i).property.2)⟩

omit [IsManifold I ∞ M] in
@[simp] theorem finiteHamiltonianCombination_apply (K : Fin n → ContinuationHamiltonianOver I M W)
    (c : Fin n → ℝ) (p : (ℝ × ℝ) × M) :
    (finiteHamiltonianCombination K c).val p = ∑ i, c i • (K i).val p := rfl

/-- All members of the family have the original continuation collars. Their
almost-complex structures remain the original ones by construction. -/
theorem ContinuationData.CylindricalEnds.finiteHamiltonianCombination
    {D : ContinuationData form} {R : ℝ} {Hm Hp : ℝ → M → ℝ}
    (hD : D.CylindricalEnds R Hm Hp) (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R)
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) :
    (D.perturbHamiltonian (JainFirst.Floer.finiteHamiltonianCombination K c).val 1).CylindricalEnds
      R Hm Hp := by
  let L := JainFirst.Floer.finiteHamiltonianCombination K c
  have hnot (s t : ℝ) (hs : s ∉ Icc (-R) R) : (s, t) ∉ ρ '' W := by
    rintro ⟨z, hz, he⟩
    have ht := hW z hz
    rw [he] at ht
    exact hs ht
  constructor
  · intro s hs t x
    rw [ContinuationData.perturbHamiltonian_eq_of_notMem D L.val 1 L.property.2
      (hnot s t (fun h ↦ (not_le_of_gt hs) h.1))]
    exact hD.1 s hs t x
  · intro s hs t x
    rw [ContinuationData.perturbHamiltonian_eq_of_notMem D L.val 1 L.property.2
      (hnot s t (fun h ↦ (not_le_of_gt hs) h.2))]
    exact hD.2 s hs t x

/-- Literal superposition of the native Hamiltonian part of the linearization. -/
theorem continuationHamiltonianDirection_finiteHamiltonianCombination
    (D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) (z : ℝ × ℝ) :
    continuationHamiltonianDirection D u (finiteHamiltonianCombination K c).val z =
      ∑ i, c i • continuationHamiltonianDirection D u (K i).val z := by
  let x := stripMap u z
  let f (i : Fin n) (y : M) := (K i).val (z, y)
  have hdiff (i : Fin n) : MDifferentiableAt I 𝓘(ℝ) (f i) x :=
    (((K i).val.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)).mdifferentiableAt
  have hX : form.hamiltonianVectorField
      (fun y ↦ (finiteHamiltonianCombination K c).val (z, y)) x =
      ∑ i, c i • form.hamiltonianVectorField (f i) x := by
    change form.hamiltonianVectorField (fun y ↦ ∑ i, (c i • f i) y) x = _
    rw [form.hamiltonianVectorField_def, TauCeti.mvfderiv_fun_sum (u := Finset.univ)
      (f := fun i ↦ c i • f i) (fun i _ ↦ (hdiff i).const_smul (c i)), map_sum]
    simp only [TauCeti.mvfderiv_const_smul_field, map_smul, form.hamiltonianVectorField_def]
  let J := D.complexStructure.tangentEndomorphism (z, x)
  change J (form.hamiltonianVectorField (fun y ↦ (finiteHamiltonianCombination K c).val (z, y)) x) =
    ∑ i, c i • J (form.hamiltonianVectorField (f i) x)
  rw [hX, map_sum]
  simp only [map_smul]

/-- On the fixed map the native nonlinear residual itself changes by the
superposition, not only to first order. -/
theorem continuationNativeResidual_finiteHamiltonianCombination
    (D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) (z : ℝ × ℝ) :
    continuationNativeResidual (D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1) u z =
      continuationNativeResidual D u z + ∑ i, c i • continuationHamiltonianDirection D u (K i).val z := by
  rw [continuationNativeResidual_perturbHamiltonian, one_smul,
    continuationHamiltonianDirection_finiteHamiltonianCombination]

variable [FiniteDimensional ℝ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}
  (u : ContinuationStrip D lower upper input output)
  (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
  (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
    ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
    ContinuousOn (fun z ↦ frame z (v z)) Ω)
  {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hω : form.IsNondegenerate) (hWΩ : W ⊆ Ω)

/-- The finite-parameter map in the weighted chart is exactly the continuous
linear combination of its geometrically constructed columns. -/
def continuationWeightedHamiltonianParameterMap (K : Fin n → ContinuationHamiltonianOver I M W) :
    (Fin n → ℝ) →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
  (Fintype.linearCombination ℝ (fun i ↦
    continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ (K i))).toContinuousLinearMap

theorem continuationWeightedHamiltonianColumn_finiteHamiltonianCombination
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) :
    continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ (finiteHamiltonianCombination K c) =
      continuationWeightedHamiltonianParameterMap (p := p) u frame hframe hκ hω hWΩ K c := by
  let F : ContinuationHamiltonianOver I M W → Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
    continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ
  have hcoe (L : ContinuationHamiltonianOver I M W) : F L =ᵐ[volume.restrict Ω] fun z ↦
      κ z • frame z (continuationHamiltonianDirection D u.map L.val (ρ z)) :=
    MemLp.coeFn_toLp _
  have hs (i : Fin n) : (⇑(c i • F (K i))) =ᵐ[volume.restrict Ω] fun z ↦
      c i • (κ z • frame z (continuationHamiltonianDirection D u.map (K i).val (ρ z))) :=
    (Lp.coeFn_smul _ _).trans ((hcoe (K i)).mono fun z hz ↦ congrArg (c i • ·) hz)
  change F (finiteHamiltonianCombination K c) = ∑ i, c i • F (K i)
  apply Lp.ext
  filter_upwards [hcoe (finiteHamiltonianCombination K c),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • F (K i)), eventually_all.2 hs]
    with z h₁ h₂ h₃
  rw [h₁, h₂, continuationHamiltonianDirection_finiteHamiltonianCombination, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₃ i, map_smul, smul_comm (κ z) (c i)]

/-- The actual weighted finite parameter response is differentiable at every
parameter and has the explicit matrix of compact-core Hamiltonian columns. -/
theorem hasFDerivAt_continuationWeightedHamiltonianColumn_finiteHamiltonianCombination
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) :
    HasFDerivAt (fun a ↦ continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ
        (finiteHamiltonianCombination K a))
      (continuationWeightedHamiltonianParameterMap (p := p) u frame hframe hκ hω hWΩ K) c := by
  simp_rw [continuationWeightedHamiltonianColumn_finiteHamiltonianCombination]
  exact (continuationWeightedHamiltonianParameterMap (p := p) u frame hframe hκ hω hWΩ K).hasFDerivAt

omit [Fact (1 ≤ p)] in
/-- At the original native solution this weighted response is literally the
weighted value of the varied nonlinear residual, since the base residual
vanishes on the open strip. -/
theorem continuationWeightedHamiltonianColumn_finiteFamily_eq_nativeResidual
    (hΩstrip : ∀ z ∈ Ω, ρ z ∈ openStrip)
    (K : Fin n → ContinuationHamiltonianOver I M W) (c : Fin n → ℝ) :
    (⇑(continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ
      (finiteHamiltonianCombination K c))) =ᵐ[volume.restrict Ω] (fun z ↦
        κ z • frame z (continuationNativeResidual
          (D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1) u.map (ρ z))) := by
  have hc : (⇑(continuationWeightedHamiltonianColumn (p := p) u frame hframe hκ hω hWΩ
      (finiteHamiltonianCombination K c))) =ᵐ[volume.restrict Ω] (fun z ↦
        κ z • frame z (continuationHamiltonianDirection D u.map (finiteHamiltonianCombination K c).val
          (ρ z))) := MemLp.coeFn_toLp _
  filter_upwards [hc, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  rw [hz, continuationNativeResidual_perturbHamiltonian, one_smul]
  have h0 : continuationNativeResidual D u.map (ρ z) = 0 := u.equation _ (hΩstrip z hzΩ)
  rw [h0, zero_add]

variable [T2Space M] [FiniteDimensional ℝ V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- At a realized Fredholm strip the genuine finite-parameter family can
always be chosen so that its weighted parameter derivative together with the
state derivative is onto. A common Banach chart and regularity for a single
choice of datum simultaneously over the whole moduli space are not assumed
or asserted here. -/
theorem exists_surjective_continuationFiniteHamiltonianFamily
    (L : X →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W),
      Surjective (L.coprod
        (continuationWeightedHamiltonianParameterMap u frame hframe hκ hω hWΩ K)) := by
  obtain ⟨m, K, hK⟩ := exists_finite_continuationHamiltonianDirections u frame hframe hκ hω L hL
    hΩ hJcr hScr hJsq hκne hp hpt hq hqt htest hW hWne hWΩ
  refine ⟨m, K, fun y ↦ ?_⟩
  obtain ⟨x, c, hc⟩ := hK y
  exact ⟨(x, c), hc.symm⟩

end JainFirst.Floer
