module

public import JainFirst.Unconditional.Polygon.Regular.NativeCover
public import JainFirst.Unconditional.Polygon.Centre.SelectedCover

/-!
# Residual regularity of the selected family on a countable native cover (PR-2)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9k and Remark 9.9 (the universal
linearized operator (9.26) is onto for deformations supported in the free region, and Sard–Smale
over a Banach space of deformations gives regularity of all moduli spaces for generic data);
McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (ii) with its proof in
§3.2 and Theorem A.5.1 (the regular parameters are the regular values of the Fredholm projection of
the universal moduli space, a residual set).

* `residual_regularParameters_of_universal` (generic): for a countable family of universal
  sections `f j : P × E j → T j` that are smooth on `U j`, with Fredholm state derivative of a fixed
  index and surjective joint derivative there, the set of parameters `a` at which every zero
  `(a, b) ∈ U j` has surjective slice derivative is residual. This is the residual half of
  `NativeInterface.allIndexRegularity_of_universal` (Banach Sard–Smale,
  `Native.Regularity.allIndices_of_universal`) after the swap of factors.
* `NativeCover G φ`: for every stable profile a countable family of centred native charts covering a
  neighbourhood of every universal solution; `nonempty_nativeCover`.
* `NativeCover.RegularAt cov a`: every zero at `a` of every chart of the cover, inside its universal
  neighbourhood, has surjective derivative of the literal section in the state and domain
  directions (Seidel's operator with the `T R^{d+1}` directions).
* **`NativeCover.residual_regularAt`**: `{a | cov.RegularAt a} ∈ residual Λ`. The joint surjectivity
  consumed is `SelectedNativeChart.regular`, i.e. the dense-direction argument of Seidel §9k
  (`V5.Native.surjective_graphPolygonAffineSection_joint_of_fredholm`, node
  `hamiltonian-relative-extension`); the Fredholm property is node `centre-fredholm`. No index value
  and no parity is used.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Chart

/-- **Banach Sard–Smale for a countable family of universal sections, residual form.** -/
theorem residual_regularParameters_of_universal {ι : Type} [Countable ι] {E T : ι → Type}
    {P : Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, CompleteSpace (T j)] [CompleteSpace P] [SecondCountableTopology P]
    (f : ∀ j, P × E j → T j) (U : ∀ j, Set (P × E j)) (dimension : ι → ℤ)
    (hsmooth : ∀ j z, z ∈ U j → ContDiffAt ℝ ∞ (f j) z)
    (hFred : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).IsFredholm)
    (hindex : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).index = dimension j)
    (hsurj : ∀ j z, z ∈ U j → Surjective (fderiv ℝ (f j) z)) :
    {a : P | ∀ j (b : E j), (a, b) ∈ U j → f j (a, b) = 0 →
      Surjective (fderiv ℝ (fun y ↦ f j (a, y)) b)} ∈ residual P := by
  let sw (j : ι) : E j × P →L[ℝ] P × E j :=
    (ContinuousLinearMap.snd ℝ (E j) P).prod (ContinuousLinearMap.fst ℝ (E j) P)
  let g (j : ι) : E j × P → T j := fun z ↦ f j (z.2, z.1)
  let V (j : ι) : Set (E j × P) := {z | (z.2, z.1) ∈ U j}
  have hg : ∀ j (z : E j × P), z ∈ V j →
      HasFDerivAt (g j) ((fderiv ℝ (f j) (z.2, z.1)).comp (sw j)) z := by
    intro j z hz
    have hd := ((hsmooth j _ hz).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp z (sw j).hasFDerivAt
  have hinl : ∀ j (z : E j × P),
      ((fderiv ℝ (f j) (z.2, z.1)).comp (sw j)).comp (ContinuousLinearMap.inl ℝ (E j) P) =
        (fderiv ℝ (f j) (z.2, z.1)).comp (ContinuousLinearMap.inr ℝ P (E j)) := by
    intro j z
    ext v; simp [sw]
  have hacc := NativeInterface.allIndexRegularity_of_universal g V dimension (fun _ ↦ ∞)
    (fun j z hz _ ↦ (hsmooth j _ hz).comp z (sw j).contDiff.contDiffAt)
    (fun j z hz _ ↦ by rw [(hg j z hz).fderiv, hinl]; exact hFred j _ hz)
    (fun j z hz _ ↦ by rw [(hg j z hz).fderiv, hinl]; exact hindex j _ hz)
    (fun j z hz _ ↦ by
      rw [(hg j z hz).fderiv]
      intro y
      obtain ⟨w, hw⟩ := hsurj j _ hz y
      refine ⟨(w.2, w.1), ?_⟩
      simpa [sw] using hw)
    (fun j ↦ by simp)
  filter_upwards [hacc.1] with a ha
  intro j b hb hzero
  have h := isRegularParameterOn_iff.mp (ha.1 j) b hb hzero
  have hd : DifferentiableAt ℝ (f j) (a, b) := (hsmooth j _ hb).differentiableAt (by simp)
  rw [fderiv_slice_eq hd]
  rw [(hg j (b, a) hb).fderiv, hinl] at h
  exact h

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- **A countable native cover of every stable profile** (PR-1 as data): countably many centred
native charts for every stable profile, such that every universal solution has a chart of the
family covering all solutions of its profile in a neighbourhood of it. -/
structure NativeCover where
  /-- The index type of the charts of each stable profile. -/
  ι : ∀ (n : ℕ), 2 ≤ n → (Fin (n + 1) → Label) → Type
  /-- Countably many charts per profile. -/
  countable : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label), Countable (ι n hn X)
  /-- The centred native charts. -/
  chart : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label), ι n hn X → CentredChart G φ hn X
  /-- Every universal solution has a chart covering a neighbourhood of it. -/
  covers : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s : UniversalSolution G φ hn X),
    ∃ j, CoversNearby (chart n hn X j) s

/-- A countable native cover exists (`exists_nativeCover`). -/
theorem nonempty_nativeCover : Nonempty (NativeCover G φ) := by
  choose ι hι c hc using exists_nativeCover G φ
  exact ⟨⟨ι, hι, c, hc⟩⟩

namespace NativeCover

variable {G φ} (cov : NativeCover G φ)

/-- **Regularity of the cover at the parameter `a`**: every zero at `a` of every chart of the
cover, inside its universal neighbourhood, has surjective derivative of the literal section in
the state and domain directions. -/
def RegularAt (a : Λ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (j : cov.ι n hn X)
    (b : (cov.chart n hn X j).chart.W × (Fin (n - 2) → ℝ)),
    (a, b) ∈ (cov.chart n hn X j).chart.U →
      (cov.chart n hn X j).chart.sectionMap (a, b) = 0 →
        Surjective (fderiv ℝ (fun y ↦ (cov.chart n hn X j).chart.sectionMap (a, y)) b)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **PR-2: the regular parameters of the cover form a residual set** (Banach Sard–Smale over the
second countable parameter space `ℓ¹`, the universal sections of the countably many charts of all
stable profiles). -/
theorem residual_regularAt : {a | cov.RegularAt a} ∈ residual Λ := by
  have : ∀ p : StableProfile, Countable (cov.ι p.1.1 p.1.2 p.2) := fun p ↦ cov.countable _ _ _
  have : SecondCountableTopology Λ := V5.Native.hamiltonianSeedParameters_secondCountable
  have : ∀ k : (Σ p : StableProfile, cov.ι p.1.1 p.1.2 p.2),
      SecondCountableTopology ((cov.chart _ _ _ k.2).chart.W × (Fin (k.1.1.1 - 2) → ℝ)) :=
    fun k ↦ by
      have : SecondCountableTopology (cov.chart _ _ _ k.2).chart.W :=
        polygonW1p_secondCountableTopology
      infer_instance
  let iS : ∀ k : (Σ p : StableProfile, cov.ι p.1.1 p.1.2 p.2),
      NormedSpace ℝ ((cov.chart _ _ _ k.2).chart.W × (Fin (k.1.1.1 - 2) → ℝ)) :=
    fun k ↦ inferInstance
  have h := residual_regularParameters_of_universal
    (ι := Σ p : StableProfile, cov.ι p.1.1 p.1.2 p.2)
    (E := fun k ↦ (cov.chart _ _ _ k.2).chart.W × (Fin (k.1.1.1 - 2) → ℝ))
    (T := fun k ↦ PolygonLp (V := Fibre)
      (harmonicPolygonSobolevData (cov.chart _ _ _ k.2).chart.d₀.val k.1.1.2
        (selectedWeight G φ)) 4)
    (fun k ↦ (cov.chart _ _ _ k.2).chart.sectionMap) (fun k ↦ (cov.chart _ _ _ k.2).chart.U)
    (fun k ↦ ((fderiv ℝ (cov.chart _ _ _ k.2).chart.sectionMap
      ((cov.chart _ _ _ k.2).chart.a, (cov.chart _ _ _ k.2).chart.centre)).comp
      (ContinuousLinearMap.inr ℝ Λ
        ((cov.chart _ _ _ k.2).chart.W × (Fin (k.1.1.1 - 2) → ℝ)))).index)
    (fun k y hy ↦ ((cov.chart _ _ _ k.2).chart.regular y hy).1)
    (fun k y hy ↦ ((cov.chart _ _ _ k.2).chart.regular y hy).2.2.1)
    (fun k y hy ↦ ((cov.chart _ _ _ k.2).chart.regular y hy).2.2.2.1)
    (fun k y hy ↦ ((cov.chart _ _ _ k.2).chart.regular y hy).2.1)
  filter_upwards [h] with a ha
  intro n hn X j b hb h0
  exact ha ⟨⟨⟨n, hn⟩, X⟩, j⟩ b hb h0

end NativeCover

end JainFirst.Unconditional.Polygon.Regular
