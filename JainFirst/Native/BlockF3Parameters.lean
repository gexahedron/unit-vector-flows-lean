module

public import JainFirst.StripCompatibleSectionAtlas
public import JainFirst.StripSectionCayleyLp
import all JainFirst.StripSectionConstraints
import all JainFirst.StripCompatibleSectionAtlas
import all JainFirst.StripParameterApproximation

/-!
# Relative compatible strip parameters in target-time coordinates

The frozen set includes both entire boundary-time slices and the whole time
cylinder over a specified target neighbourhood. The parameter space is the
closed compatible Cayley subspace in the existing supported `C^k` norm. Its
compatible chart, completeness, second countability and exact parameter
derivative are inherited from the section machinery.

The new support argument gives exact lifts for all compatible tests away from
the frozen set, using one compact support chosen before the strip. The final
lemma is the relative-support input to the cokernel argument. These are target
chart statements; a global chart on the sphere-product tangent bundle is not
postulated.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

section Frozen

variable {X F : Type*} [Zero F]

/-- Both global endpoint slices and every time over the frozen target set. -/
def frozenSet (U : Set X) : Set (ℝ × X) :=
  {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2 ∈ U}

/-- The available target-time region is disjoint from every frozen point. -/
theorem free_disjoint_frozen (U : Set X) :
    Disjoint (Ioo (0 : ℝ) 1 ×ˢ Uᶜ) (frozenSet U) := by
  rw [disjoint_left]
  rintro q ⟨ht, hx⟩ (h₀ | h₁ | hU)
  · exact (ne_of_gt ht.1) h₀
  · exact (ne_of_lt ht.2) h₁
  · exact hx hU

/-- A supported relative test vanishes on both entire endpoint slices and near corners. -/
theorem eqOn_zero_frozen_of_tsupport {U : Set X} [TopologicalSpace X] [TopologicalSpace F]
    {Y : ℝ × X → F} (hY : tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ Uᶜ) :
    EqOn Y 0 (frozenSet U) := by
  intro q hq
  exact image_eq_zero_of_notMem_tsupport fun hs ↦
    (disjoint_left.1 (free_disjoint_frozen U)) (hY hs) hq

end Frozen

section Parameters

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {K : Compacts (ℝ × V)}
  (σ : ℝ × V → SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) (U : Set V)

/-- The actual relative Banach coordinate space of compatible strip paths. -/
abbrev RelativeParameters :=
  cayleySectionDirections (k := k) (K := K) σ J (frozenSet U)

/-- The relative space is complete in its inherited supported section norm. -/
theorem completeSpace_relativeParameters :
    CompleteSpace (RelativeParameters (k := k) (K := K) σ J U) := inferInstance

/-- Relative parameters have a second-countable topology. -/
theorem secondCountable_relativeParameters :
    SecondCountableTopology (RelativeParameters (k := k) (K := K) σ J U) := inferInstance

/-- The compatible relative coordinate domain is open in the stated Banach space. -/
theorem isOpen_relativeCoordinateDomain (hJ : ∀ q, (σ q).Compatible (J q))
    (hq : Continuous (fun p : (ℝ × V) × V ↦ σ p.1 p.2 (J p.1 p.2))) :
    IsOpen (compatibleSectionCoordinateDomain (k := k) (K := K)
      σ J (frozenSet U)) :=
  isOpen_compatibleSectionCoordinateDomain σ J (frozenSet U) hJ hq

/-- Exact relative boundary conditions survive reconstruction of the compatible field. -/
theorem relativeIncrement_frozen
    (f : compatibleSectionIncrements (k := k) (K := K) σ J (frozenSet U)) :
    (∀ x, f.val (0, x) = 0) ∧ (∀ x, f.val (1, x) = 0) ∧
      ∀ r x, x ∈ U → f.val (r, x) = 0 := by
  exact ⟨fun x ↦ f.property.2 (Or.inl rfl),
    fun x ↦ f.property.2 (Or.inr (Or.inl rfl)),
    fun r x hx ↦ f.property.2 (Or.inr (Or.inr hx))⟩

/-- A genuine relative compatible chart, with the actual section norm on both sides. -/
def relativeCompatibleChart (hJ : ∀ q, (σ q).Compatible (J q))
    (hA : ContDiff ℝ k fun q ↦ LinearMap.toContinuousLinearMap (J q).toLinearMap) :
    compatibleSectionIncrements (k := k) (K := K) σ J (frozenSet U) ≃ₜ
      compatibleSectionCoordinateDomain (k := k) (K := K) σ J (frozenSet U) :=
  compatibleSectionCayleyHomeomorph σ J (frozenSet U) hJ hA

end Parameters

section Lifts

variable {S V : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  (σ : ℝ × V → SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) (U : Set V)
  (hA : ContDiff ℝ k fun q ↦ LinearMap.toContinuousLinearMap (J q).toLinearMap)
  (hJ : ∀ q, (σ q).Invariant (J q))
  {v : S → ℝ × V} (hv : Continuous v) {w : S → V} (hw : MemLp w p μ)

/-- Multiplying by a fixed spatial cutoff preserves all relative constraints.
Every supported compatible test is an exact image of the genuine Cayley derivative. -/
theorem exact_lift_relativeParameter_of_cutoff (L : Compacts V)
    {ρ : V → ℝ} (hρ : ContDiff ℝ k ρ) (hρL : tsupport ρ ⊆ L)
    (hρone : ∀ z, ρ (v z).2 = 1)
    {Y : ℝ × V → V →L[ℝ] V} (hY : ContDiff ℝ k Y)
    (hsupport : tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ Uᶜ)
    (hYJ : ∀ q, (Y q).toLinearMap ∈ (σ q).compatibleTangentSpace (J q)) :
    ∃ C : RelativeParameters (k := k) (K := timeParameterSupport 0 1 L) σ J U,
      cayleyParameterAction σ J (frozenSet U) hA hv hw hJ C =ᵐ[μ]
        fun z ↦ Y (v z) (w z) := by
  let Z : ℝ × V → V →L[ℝ] V := fun q ↦ ρ q.2 • Y q
  have hZ : ContDiff ℝ k Z := (hρ.comp contDiff_snd).smul hY
  have hZsupport : tsupport Z ⊆ timeParameterSupport 0 1 L := by
    have hspatial : tsupport Z ⊆ Prod.snd ⁻¹' (L : Set V) := by
      apply closure_minimal _ (L.isCompact.isClosed.preimage continuous_snd)
      intro q hq
      by_contra hnot
      have hz : ρ q.2 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hρL h)
      exact hq (by simp [Z, hz])
    intro q hq
    exact ⟨Ioo_subset_Icc_self
      (hsupport (tsupport_smul_subset_right (fun q : ℝ × V ↦ ρ q.2) Y hq)).1,
      hspatial hq⟩
  have hZfrozen : EqOn Z 0 (frozenSet U) := by
    intro q hq
    simp only [Z, eqOn_zero_frozen_of_tsupport hsupport hq, Pi.zero_apply, smul_zero]
  have hZJ (q : ℝ × V) : (Z q).toLinearMap ∈ (σ q).compatibleTangentSpace (J q) :=
    Submodule.smul_mem _ _ (hYJ q)
  obtain ⟨C, hC⟩ := exact_lift_cayleyParameterAction σ J (frozenSet U) hA hv hw hJ
    hZ hZsupport hZfrozen hZJ
  exact ⟨C, by simpa only [Z, hρone, one_smul] using hC⟩

/-- One actual Banach space lifts every permitted local test, uniformly over maps
with image in the fixed compact spatial set. The space is chosen before the strip. -/
theorem exists_uniform_relativeParameter_lifts {D : Set V} (hD : IsCompact D) :
    ∃ L : Compacts V, ∀ (v : S → ℝ × V) (hv : Continuous v),
      (∀ z, (v z).2 ∈ D) → ∀ (w : S → V) (hw : MemLp w p μ),
      ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ k Y →
        tsupport Y ⊆ Ioo (0 : ℝ) 1 ×ˢ Uᶜ →
        (∀ q, (Y q).toLinearMap ∈ (σ q).compatibleTangentSpace (J q)) →
        ∃ C : RelativeParameters (k := k) (K := timeParameterSupport 0 1 L) σ J U,
          cayleyParameterAction σ J (frozenSet U) hA hv hw hJ C =ᵐ[μ]
            fun z ↦ Y (v z) (w z) := by
  obtain ⟨ρ, hρ, _, hρone, hρc, _⟩ :=
    hD.exists_contDiff_cutoff isOpen_univ (subset_univ D)
  refine ⟨⟨tsupport ρ, hρc.isCompact⟩, fun v hv hvD w hw Y hY hs hYJ ↦ ?_⟩
  exact exact_lift_relativeParameter_of_cutoff σ J U hA hJ hv hw _
    (hρ.of_le (by exact_mod_cast le_top)) Subset.rfl
    (fun z ↦ interior_subset (hρone (hvD z))) hY hs hYJ

end Lifts

end JainFirst.Native.Slice.Block.F3
