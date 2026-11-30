module

public import JainFirst.Unconditional.Polygon.Chart.OrbitLaw
public import JainFirst.NativeInterface.V2.UnaryStripRigidEquivalence
public import TauCeti.Analysis.Fredholm.Criteria
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.Polygon.Chart.OrbitLaw
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.NativeInterface.V2.UnitBoundary

/-!
# The unary (strip) orbit law from realized strip charts

Strips are not stable, so their degree law does not come from polygon charts. It comes from the
sliced strip charts of the pair data and the identification of the unary moduli with the strip
translation quotient.

* `stripFixedIndex_eq_one_of_isolated`: at an isolated point of the strip translation quotient in
  the target of a realized strip chart (`StripChart.Realized`), the full-state derivative at the
  chart zero has index `1`. The isolated-zero lemma is applied on the FULL state space to the
  augmented section `w ↦ (sectionMap w, slice w)`, whose derivative `fixed.prod slice` is onto
  (the normalized orbit `o` of `StripIndexRealization` has `slice o = 1`, `fixed o = 0`) with
  kernel the kernel of the sliced operator; no calculus on the kernel subtype is used.
* `PairRegularParity`: regularity and parity **on the same chart**: every isolated strip orbit
  lies in the target of a realized strip chart whose full-state derivative at every regional zero
  has the parity `degree input - degree output`.
* `unaryOrbitLaw_of_pairRegularParity`: the unary moduli realization (`UnaryStripRealization`)
  and `PairRegularParity` for every pair give `UnaryOrbitLaw D`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Polygon.Chart

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- **Sliced index at an isolated sliced zero** (generic). Let `sec` be `C¹` near a zero `w₀`
lying on the slice `slice = 0`, with derivative `D` at `w₀`, a normalized orbit `o`
(`slice o = 1`, `D o = 0`), Fredholm and onto sliced derivative `D ∘ ι` (`ι` the inclusion of the
slice kernel). If `w₀` is isolated among the zeros of `sec` on the slice, the sliced derivative has
index `0`. The isolated-zero lemma is applied on the full space to `w ↦ (sec w, slice w)`, with
derivative `D.prod slice`. -/
theorem slicedIndex_eq_zero_of_isolated {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {sec : W → F} {U : Set W} {w₀ : W} (hU : U ∈ 𝓝 w₀) (hsec : ContDiffOn ℝ 1 sec U)
    (slice : W →L[ℝ] ℝ) {D : W →L[ℝ] F} (hD : HasFDerivAt sec D w₀) (hz : sec w₀ = 0)
    (hs : slice w₀ = 0) {o : W} (hso : slice o = 1) (hfo : D o = 0)
    (hSurj : Surjective (D.comp slice.ker.subtypeL))
    (hFred : (D.comp slice.ker.subtypeL).IsFredholm)
    (hiso : ∀ᶠ y in 𝓝 w₀, sec y = 0 → slice y = 0 → y = w₀) :
    (D.comp slice.ker.subtypeL).index = 0 := by
  let S := D.comp slice.ker.subtypeL
  let g : W → F × ℝ := fun y ↦ (sec y, slice y)
  let T : W →L[ℝ] F × ℝ := D.prod slice
  have hg : ContDiffOn ℝ 1 g U := hsec.prodMk slice.contDiff.contDiffOn
  have hfd : fderiv ℝ g w₀ = T := (hD.prodMk slice.hasFDerivAt).fderiv
  have hTsurj : Surjective T := by
    rintro ⟨y, r⟩
    obtain ⟨k, hk⟩ := hSurj y
    refine ⟨k.val + r • o, ?_⟩
    have hk' : D k.val = y := hk
    have hks : slice k.val = 0 := k.property
    change (D (k.val + r • o), slice (k.val + r • o)) = (y, r)
    rw [map_add, map_add, map_smul, map_smul, hk', hks, hfo, hso, smul_zero, add_zero, zero_add,
      smul_eq_mul, mul_one]
  have hKer : LinearMap.ker (T : W →ₗ[ℝ] F × ℝ) =
      (LinearMap.ker (S : slice.ker →ₗ[ℝ] F)).map slice.ker.subtype := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_map]
    constructor
    · intro hw
      have h1 : D w = 0 := congrArg Prod.fst hw
      have h2 : slice w = 0 := congrArg Prod.snd hw
      exact ⟨⟨w, h2⟩, h1, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : D k.val = 0 := hk
      have hks : slice k.val = 0 := k.property
      change (D k.val, slice k.val) = 0
      rw [hk', hks]
      rfl
  have hfinS : FiniteDimensional ℝ (LinearMap.ker (S : slice.ker →ₗ[ℝ] F)) :=
    hFred.finite_ker
  have hfinT : FiniteDimensional ℝ (LinearMap.ker (T : W →ₗ[ℝ] F × ℝ)) := by
    rw [hKer]
    infer_instance
  have hTF : T.IsFredholm := ContinuousLinearMap.IsFredholm.of_surjective hTsurj
  have hiso' : ∀ᶠ y in 𝓝 w₀, g y = 0 → y = w₀ := by
    filter_upwards [hiso] with y hy h0
    exact hy (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  have h0 := index_eq_zero_of_isolated_zero hU hg (show g w₀ = 0 from Prod.ext hz hs)
    (hfd ▸ hTF) (hfd ▸ hTsurj) hiso'
  rw [hfd, ContinuousLinearMap.index_of_surjective T hTsurj] at h0
  have hTbot : LinearMap.ker (T : W →ₗ[ℝ] F × ℝ) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by exact_mod_cast h0)
  have hSbot : LinearMap.ker (S : slice.ker →ₗ[ℝ] F) = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    have hkT : (k.val : W) ∈ LinearMap.ker (T : W →ₗ[ℝ] F × ℝ) := by
      rw [hKer]
      exact ⟨k, hk, rfl⟩
    rw [hTbot] at hkT
    have : (k : W) = 0 := hkT
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext this)
  change S.index = 0
  rw [ContinuousLinearMap.index_of_surjective S hSurj]
  have : Module.finrank ℝ (LinearMap.ker (S : slice.ker →ₗ[ℝ] F)) = 0 := by
    rw [hSbot, finrank_bot]
  exact_mod_cast this

/-- **Expected dimension of an isolated strip orbit.** At an isolated point `q` of the strip
translation quotient in the target of a realized strip chart, the full-state derivative at the
chart zero `(c.quotientChart.symm q)` has Fredholm index `1`. -/
theorem stripFixedIndex_eq_one_of_isolated {A : PairData (form := form)} {L₀ L₁ : Set M}
    {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    {lower upper : BraneData I M} (c : StripChart A input output p δ)
    (hc : c.Realized A input output lower upper) (q : NativeInterface.StripModuli input output)
    (hq : IsOpen ({q} : Set (NativeInterface.StripModuli input output)))
    (hqc : q ∈ c.quotientChart.target) :
    ∃ b ∈ c.region, c.sectionMap b = 0 ∧ (fderiv ℝ c.sectionMap b).index = 1 := by
  have : CompleteSpace (StripW1p δ c.planes p) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨hsec, -, hsource, -, hzero⟩ := hc
  obtain ⟨-, -, -, -, hOpen, -, -, hSmooth, -⟩ := hsec
  let e := c.quotientChart
  let b := e.symm q
  have hbs : b ∈ e.source := e.map_target hqc
  have hbq : e b = q := e.right_inv hqc
  have hbU : b.val.val ∈ c.region := by
    have h := hsource ▸ hbs
    exact h
  have hw₀ker : c.slice b.val.val = 0 := b.val.property
  have hw₀z : c.sectionMap b.val.val = 0 := b.property
  -- isolation of the chart zero among the zeros of the augmented section on the full space
  have hSopen : IsOpen (e.source ∩ e ⁻¹' {q}) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hq
  have hSeq : ∀ y ∈ e.source ∩ e ⁻¹' {q}, y = b := by
    rintro y ⟨hys, hyq⟩
    have h1 : e.symm (e y) = y := e.left_inv hys
    rw [show e y = q from hyq] at h1
    exact h1.symm
  obtain ⟨W₁, hW₁, hW₁eq⟩ := isOpen_induced_iff.mp hSopen
  obtain ⟨W₂, hW₂, hW₂eq⟩ := isOpen_induced_iff.mp hW₁
  have hbW₁ : b.val ∈ W₁ := by
    have : b ∈ Subtype.val ⁻¹' W₁ := by
      rw [hW₁eq]
      exact ⟨hbs, hbq⟩
    exact this
  have hbW₂ : b.val.val ∈ W₂ := by
    have : b.val ∈ Subtype.val ⁻¹' W₂ := by
      rw [hW₂eq]
      exact hbW₁
    exact this
  have hiso : ∀ᶠ y in 𝓝 b.val.val, c.sectionMap y = 0 → c.slice y = 0 → y = b.val.val := by
    filter_upwards [hW₂.mem_nhds hbW₂] with y hyW hy0 hys
    let k : c.slice.ker := ⟨y, hys⟩
    have hk : k ∈ W₁ := by
      have : k ∈ Subtype.val ⁻¹' W₂ := hyW
      rwa [hW₂eq] at this
    have hmem : (⟨k, hy0⟩ : {k : c.slice.ker // c.sectionMap k.val = 0}) ∈
        Subtype.val ⁻¹' W₁ := hk
    rw [hW₁eq] at hmem
    exact congrArg (fun z : {k : c.slice.ker // c.sectionMap k.val = 0} ↦ z.val.val) (hSeq _ hmem)
  -- the derivative data of the realized chart at the zero
  obtain ⟨-, -, hFD, hSurj, hso, hfo, -, -, hFsl, hidx, -⟩ := hzero b.val.val hbU hw₀z
  have h0 := slicedIndex_eq_zero_of_isolated (hOpen.mem_nhds hbU)
    (hSmooth.of_le (by exact_mod_cast le_top)) c.slice hFD hw₀z hw₀ker hso hfo hSurj hFsl hiso
  refine ⟨b.val.val, hbU, hw₀z, ?_⟩
  have := hidx.symm.trans h0
  omega

/-- **Regularity and parity on the same strip chart**: every isolated strip orbit lies in the
target of a realized strip chart whose full-state derivative at every regional zero has the parity
`degree input - degree output`. -/
@[expose] def PairRegularParity (A : PairData (form := form)) {L₀ L₁ : Set M}
    (lower upper : BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (degree : Chord A L₀ L₁ → ZMod 2) : Prop :=
  ∀ (input output : Chord A L₀ L₁) (q : NativeInterface.StripModuli input output),
    IsOpen ({q} : Set (NativeInterface.StripModuli input output)) →
    ∃ c : StripChart A input output p δ, c.Realized A input output lower upper ∧
      q ∈ c.quotientChart.target ∧
      ∀ b ∈ c.region, c.sectionMap b = 0 →
        ((fderiv ℝ c.sectionMap b).index : ZMod 2) = degree input - degree output

/-- The degree law of one isolated strip orbit. -/
theorem degree_of_pairRegularParity {A : PairData (form := form)} {L₀ L₁ : Set M}
    {lower upper : BraneData I M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    {degree : Chord A L₀ L₁ → ZMod 2}
    (h : PairRegularParity A lower upper p δ degree) {input output : Chord A L₀ L₁}
    (q : NativeInterface.StripModuli input output)
    (hq : IsOpen ({q} : Set (NativeInterface.StripModuli input output))) :
    degree output = degree input + 1 := by
  obtain ⟨c, hc, hqc, hpar⟩ := h input output q hq
  obtain ⟨b, hb, hb0, hidx⟩ := stripFixedIndex_eq_one_of_isolated c hc q hq hqc
  have h1 := hpar b hb hb0
  rw [hidx] at h1
  push_cast at h1
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h1 - h2

variable {O : Type} {L : O → Set M}

/-- **Unary orbit law from the pair charts.** -/
theorem unaryOrbitLaw_of_pairRegularParity (D : Geometry (form := form) L)
    (hreal : ∀ a b, UnaryStripRealization D a b)
    (hpair : ∀ a b, ∃ (lower upper : BraneData I M) (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (δ : ℝ),
      PairRegularParity (D.pairData a b) (L₀ := L a) (L₁ := L b) lower upper p δ
        (D.degree a b)) :
    UnaryOrbitLaw D := by
  intro X x z q hq
  obtain ⟨a, b, rfl⟩ : ∃ a b, X = ![a, b] :=
    ⟨X 0, X 1, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨input, rfl⟩ : ∃ input, x = unaryInputs D a b input :=
    ⟨x 0, funext fun k ↦ by fin_cases k; rfl⟩
  obtain ⟨e, -⟩ := hreal a b input z
  have he : IsOpen ({e q} : Set (NativeInterface.StripModuli input z)) := by
    rw [← image_singleton]
    exact e.isOpen_image.mpr hq
  obtain ⟨lower, upper, p, hp, δ, h⟩ := hpair a b
  have hdeg := degree_of_pairRegularParity h (e q) he
  rw [Fin.sum_univ_one]
  change D.degree a b z = D.degree a b input + (2 - 1)
  rw [hdeg]
  ring

end JainFirst.Unconditional.Polygon.Orbit
