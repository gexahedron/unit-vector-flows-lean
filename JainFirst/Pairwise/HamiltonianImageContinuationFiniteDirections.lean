module

public import JainFirst.Pairwise.HamiltonianImageContinuationUniversal
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Finite actual Hamiltonian directions at a fixed continuation strip

A compactly supported Hamiltonian variation gives a compactly supported
weighted response in the native chart. Thus no density or parameter-lift
hypothesis is needed to choose finitely many actual Hamiltonian variations
spanning a realized state cokernel at this strip, even at a stationary map.
This is a fixed-strip assertion; it is not a moduli-space finiteness statement.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "ρ" => Complex.equivRealProdCLM

variable {E H M V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens ℂ} {W : Set ℂ} {p q : ℝ≥0∞}
  {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}
  (u : ContinuationStrip D lower upper input output)
  (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
  (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
    ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
    ContinuousOn (fun z ↦ frame z (v z)) Ω)
  {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hω : form.IsNondegenerate)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- Smooth compactly supported Hamiltonian families whose source support is
inside the prescribed window. -/
def ContinuationHamiltonianOver (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] (W : Set ℂ) :=
  {K : ContinuationHamiltonian I M // HasCompactSupport (K : (ℝ × ℝ) × M → ℝ) ∧
    tsupport (K : (ℝ × ℝ) × M → ℝ) ⊆ (ρ '' W) ×ˢ univ}

include hframe hκ hω in
omit [T2Space M] in
/-- The actual weighted response is in Lp: the source projection of the
support is compact and contained in the interior chart. -/
theorem memLp_continuationWeightedHamiltonianDirection (hWΩ : W ⊆ Ω)
    (K : ContinuationHamiltonianOver I M W) :
    MemLp (fun z ↦ κ z • frame z (continuationHamiltonianDirection D u.map K.val (ρ z)))
      p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) := by
  let A := (ρ).symm '' (Prod.fst '' tsupport (K.val : (ℝ × ℝ) × M → ℝ))
  have hA : IsCompact A := (K.property.1.image continuous_fst).image (ρ).symm.continuous
  have hAW : A ⊆ W := by
    rintro z ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwρ⟩ := (K.property.2 ha).1
    rw [← hwρ, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  let f (z : ℂ) := κ z • frame z (continuationHamiltonianDirection D u.map K.val (ρ z))
  have hzero : ∀ z ∉ A, f z = 0 := by
    intro z hz
    have hK0 : (fun x : M ↦ K.val (ρ z, x)) = fun _ ↦ 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (f := K.val) fun hx ↦
        hz ⟨ρ z, mem_image_of_mem Prod.fst hx, (ρ).symm_apply_apply z⟩
    change κ z • frame z (D.complexStructure.tangentEndomorphism (ρ z, stripMap u.map (ρ z))
      (form.hamiltonianVectorField (fun x ↦ K.val (ρ z, x)) (stripMap u.map (ρ z)))) = 0
    rw [hK0, form.hamiltonianVectorField_const]
    simp
  have hfc : ContinuousOn f Ω := hκ.smul (hframe _
    (((continuous_continuationHamiltonianDirection hω D u.map K.val
      u.continuous_stripMap).comp (ρ).continuous).continuousOn))
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ A
    · exact (hfc z (hWΩ (hAW hz))).continuousAt (Ω.isOpen.mem_nhds (hWΩ (hAW hz)))
    · have houtside : ∀ᶠ w in 𝓝 z, w ∈ Aᶜ := hA.isClosed.isOpen_compl.mem_nhds hz
      have heq : f =ᶠ[𝓝 z] (fun _ ↦ 0) := houtside.mono fun w hw ↦ hzero w hw
      exact (continuousAt_congr heq).2 continuousAt_const
  have hfK : HasCompactSupport f := hA.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz ↦ not_not.mp fun hn ↦ hz (hzero z hn)) hA.isClosed)
  exact hc.memLp_of_hasCompactSupport hfK

omit [T2Space M] in
/-- The canonically realized Lp column of a smooth compact-core variation. -/
def continuationWeightedHamiltonianColumn (hWΩ : W ⊆ Ω) (K : ContinuationHamiltonianOver I M W) :
    Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
  (memLp_continuationWeightedHamiltonianDirection u frame hframe hκ hω hWΩ K).toLp _

variable [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- At each strip with a realized Fredholm state derivative, one can choose
finitely many smooth compact-core Hamiltonians whose *actual* weighted
responses span the state cokernel. The output expresses arbitrary forcing
as a sum of the realized state response and the finite parameter response.
There is no premise about a preexisting parameter space or lift. -/
theorem exists_finite_continuationHamiltonianDirections
    (L : X →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω) :
    ∃ (n : ℕ) (K : Fin n → ContinuationHamiltonianOver I M W),
      ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)), ∃ (x : X) (c : Fin n → ℝ),
        y = L x + ∑ i, c i • continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ (K i) := by
  classical
  let Y := Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))
  let T := ContinuationHamiltonianOver I M W
  let F : T → Y := continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ
  let S := Submodule.span ℝ (range F)
  have hSurj : Surjective (L.coprod S.subtypeL) := by
    apply surjective_continuationWeightedUniversal_of_hamiltonianDirections L S.subtypeL hL
      hΩ hJcr hScr hJsq hκ hκne hp hpt hq hqt htest hω u frame hframe hW hWne hWΩ
    intro K hKc hKW
    let K' : T := ⟨K, hKc, hKW⟩
    exact ⟨F K', subset_closure ⟨⟨F K', Submodule.subset_span (mem_range_self K')⟩, rfl⟩,
      MemLp.coeFn_toLp _⟩
  let G : Y →ₗ[ℝ] Y ⧸ L.range := L.range.mkQ
  let _: FiniteDimensional ℝ (Y ⧸ L.range) := hL.finite_coker
  have hSG : S.map G = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective z
    obtain ⟨⟨x, b⟩, hxb⟩ := hSurj y
    change L x + (b : Y) = y at hxb
    have hL0 : G (L x) = 0 := (Submodule.Quotient.mk_eq_zero L.range).2 ⟨x, rfl⟩
    refine ⟨b, b.property, ?_⟩
    change G (b : Y) = G y
    rw [← hxb, map_add, hL0, zero_add]
  have hTop : Submodule.span ℝ (range (G ∘ F)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span]
    exact hSG
  obtain ⟨a, ha, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (range (G ∘ F))
  choose K hK using ha
  refine ⟨_, K, ?_⟩
  intro y
  have hEy : G y ∈ LinearMap.range (Fintype.linearCombination ℝ a) := by
    rw [Fintype.range_linearCombination, hspan, hTop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hEy
  have hC : G (∑ i, c i • F (K i)) = G y := by
    rw [map_sum]
    simp only [map_smul]
    simpa only [Fintype.linearCombination_apply, ← hK, Function.comp_apply] using hc
  have hker : y - ∑ i, c i • F (K i) ∈ L.range := by
    apply (Submodule.Quotient.mk_eq_zero L.range).1
    change G (y - ∑ i, c i • F (K i)) = 0
    rw [map_sub, hC, sub_self]
  obtain ⟨x, hx⟩ := hker
  exact ⟨x, c, (eq_add_of_sub_eq hx.symm)⟩

end JainFirst.Floer
