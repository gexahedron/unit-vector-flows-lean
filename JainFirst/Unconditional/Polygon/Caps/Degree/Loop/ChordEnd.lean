module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-!
# Brane frames in the end chart near the end chord (CD-5, step P, chord end)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h: at the end chord the transported positive brane bases
`braneLowerBasis`, `braneUpperBasis` (the bases of `InputBraneCompatible`/`OutputBraneCompatible`) are the chart frames of
positively oriented brane bases at the chord's end points. Along any path of brane points in the chart source ending at
the chord (`chartFrame_pos_of_path`) the chart frames of positively oriented bases are positively related to them:

* **`chordEnd_lower_pos`**: the lower brane `ι` (side `b = false`), frames `d(ψ ∘ ι)`;
* **`chordEnd_upper_pos`**: the moved upper brane `φ_{1,0} ∘ ι` (side `b = true`), frames `d(ψ ∘ φ_{1,0} ∘ ι)`.

The brane label is a variable `ℓ` with `ℓ = XL k` resp. `ℓ = XU k`, so that the side frames (whose brane is indexed by
`sideLabels X (side b)`) can be compared without casts.
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.NativeInterface.V2.MarkedAffineSplice

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "Iₛ" => sphereProductModel Dt
local notation "Pt" => (Dt → UnitSphere)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "σ" => sphereProductForm_isSymplectic Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "XL" k:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) k
local notation "XU" k:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) k

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **Lower chord end**: chart frames of positively oriented lower brane bases along a path in the chart source ending
at the chord's start point are positively related to the lower brane frame of the end. -/
theorem chordEnd_lower_pos [Nonempty Dt] (k : Fin (n + 1)) {ℓ : Label} (hℓ : ℓ = XL k)
    (c : C(ChordInterval, Pt)) (hc : ∀ t, c t ∈ range (graphBranes G φ (V2.decoration ℓ)).embedding)
    (hsrc : ∀ t, c t ∈ (selectedEndChart M k).source)
    (hc1 : c chordFinish = (selectedEndChord M k).val chordStart)
    {p₀ : (graphBranes G φ (V2.decoration ℓ)).carrier}
    (hp₀ : (graphBranes G φ (V2.decoration ℓ)).embedding p₀ = c chordStart)
    (β₀ : Basis (Fin rk) ℝ (TangentSpace (graphBranes G φ (V2.decoration ℓ)).model p₀))
    (hβ₀ : β₀.orientation = graphBraneChordFibreOrientation G φ (V2.decoration ℓ) p₀) :
    ∃ Q : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (mfderiv (graphBranes G φ (V2.decoration ℓ)).model 𝓘(ℝ, Fibre)
          (selectedEndChart M k ∘ (graphBranes G φ (V2.decoration ℓ)).embedding) p₀).toLinearMap ∘ₗ
        (β₀.equivFun.symm : (Fin rk → ℝ) →ₗ[ℝ] _) = loopSideFrame M k false ∘ₗ Q ∧
      0 < LinearMap.det Q := by
  subst hℓ
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (XL k))
  let : IsManifold (graphBranes G φ (V2.decoration (XL k))).model ∞
    (graphBranes G φ (V2.decoration (XL k))).carrier := hB.1
  let : IsManifold (graphBranes G φ (V2.decoration (XL k))).model 1
    (graphBranes G φ (V2.decoration (XL k))).carrier := IsManifold.of_le (n := ∞) (by simp)
  let : (graphBranes G φ (V2.decoration (XL k))).model.Boundaryless := graphBranes_model_boundaryless G φ _
  let : Nonempty (Fin rk) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hH := selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X k
  have hg := (selectedEndChord_spec M k).1
  have h₀ := (selectedEndChord_spec M k).2.2.1
  have hP : (selectedEndChart M k).toOpenPartialHomeomorph.IsImage (range (graphBranes G φ (V2.decoration (XL k))).embedding)
      (selectedEndModel M k).c.lowerPlane := by
    change (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (graphBranes G φ (V2.decoration (XL k))).support _
    rw [graphBranes_support]
    exact h₀
  set q₁ := braneLowerParam G φ (FloerGeometry.stripDataAtEnd (Base) X k) hH (selectedEndChord M k)
  have hq₁ : (graphBranes G φ (V2.decoration (XL k))).embedding q₁ = c chordFinish :=
    (braneLowerParam_image G φ (FloerGeometry.stripDataAtEnd (Base) X k) hH (selectedEndChord M k)).trans hc1.symm
  set b₁ := graphBraneChordPositiveBasis G φ (V2.decoration (XL k)) q₁
  have hb₁ : b₁.orientation = (graphBraneChordOrientation G φ (V2.decoration (XL k))).orientationAt q₁ := by
    rw [graphBraneChordPositiveBasis_orientation G φ (V2.decoration (XL k)) q₁]
    rfl
  have hβ₀' : β₀.orientation = (graphBraneChordOrientation G φ (V2.decoration (XL k))).orientationAt p₀ := by
    unfold graphBraneChordFibreOrientation at hβ₀
    exact hβ₀
  obtain ⟨Q, hQ, hdet⟩ := chartFrame_pos_of_path (graphBraneChordOrientation G φ (V2.decoration (XL k)))
    hB.2.1.isSmoothEmbedding hP c hc hsrc (q₁ := q₁) hq₁ b₁ hb₁ (p₀ := p₀) hp₀ β₀ hβ₀'
  refine ⟨Q, ?_, hdet⟩
  rw [hQ]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  have hemb := (hB.2.1.isImmersion.contMDiff q₁).mdifferentiableAt (x := q₁) (by simp)
  have hsrc₁ : (graphBranes G φ (V2.decoration (XL k))).embedding q₁ ∈ (selectedEndChart M k).source := hq₁ ▸ hsrc _
  have hψ := (selectedEndChart M k).mdifferentiableAt (by simp) hsrc₁
  have himg := braneLowerParam_image G φ (FloerGeometry.stripDataAtEnd (Base) X k) hH (selectedEndChord M k)
  have hL : ∀ y, (mfderiv (graphBranes G φ (V2.decoration (XL k))).model 𝓘(ℝ, Fibre)
      (selectedEndChart M k ∘ (graphBranes G φ (V2.decoration (XL k))).embedding) q₁ y : Fibre) =
        partialChartFrame (selectedEndChart M k) _ hg
          (mfderiv (graphBranes G φ (V2.decoration (XL k))).model Iₛ
            (graphBranes G φ (V2.decoration (XL k))).embedding q₁ y) := by
    intro y
    rw [mfderiv_comp q₁ hψ hemb]
    change mfderiv Iₛ 𝓘(ℝ, Fibre) (selectedEndChart M k) ((graphBranes G φ (V2.decoration (XL k))).embedding q₁)
      (mfderiv (graphBranes G φ (V2.decoration (XL k))).model Iₛ
        (graphBranes G φ (V2.decoration (XL k))).embedding q₁ y) = _
    rw [mfderiv_congr_point ((selectedEndChart M k) : Pt → Fibre) himg,
      ← partialChartFrame_toContinuousLinearMap (selectedEndChart M k) _ hg]
    rfl
  have hR : loopSideFrame M k false v = partialChartFrame (selectedEndChart M k) _ hg
      (mfderiv (graphBranes G φ (V2.decoration (XL k))).model Iₛ
        (graphBranes G φ (V2.decoration (XL k))).embedding q₁ (b₁.equivFun.symm v)) := by
    simp only [loopSideFrame, Bool.false_eq_true, ↓reduceIte, basisFrame, loopLowerBasis, braneLowerBasis,
      Basis.map_equivFun, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply, Submodule.subtype_apply]
    rfl
  change (mfderiv (graphBranes G φ (V2.decoration (XL k))).model 𝓘(ℝ, Fibre)
      (selectedEndChart M k ∘ (graphBranes G φ (V2.decoration (XL k))).embedding) q₁
        (b₁.equivFun.symm v) : Fibre) = _
  exact (hL _).trans hR.symm

/-- **Upper chord end**: chart frames of the moved upper brane `φ_{1,0} ∘ ι` on positively oriented bases, along a path in
the chart source ending at the chord's start point, are positively related to the upper brane frame of the end. -/
theorem chordEnd_upper_pos [Nonempty Dt] (k : Fin (n + 1)) {ℓ : Label} (hℓ : ℓ = XU k)
    (c : C(ChordInterval, Pt))
    (hc : ∀ t, c t ∈ range (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
      (graphBranes G φ (V2.decoration ℓ)).embedding))
    (hsrc : ∀ t, c t ∈ (selectedEndChart M k).source)
    (hc1 : c chordFinish = (selectedEndChord M k).val chordStart)
    {p₀ : (graphBranes G φ (V2.decoration ℓ)).carrier}
    (hp₀ : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0
      ((graphBranes G φ (V2.decoration ℓ)).embedding p₀) = c chordStart)
    (β₀ : Basis (Fin rk) ℝ (TangentSpace (graphBranes G φ (V2.decoration ℓ)).model p₀))
    (hβ₀ : β₀.orientation = graphBraneChordFibreOrientation G φ (V2.decoration ℓ) p₀) :
    ∃ Q : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (mfderiv (graphBranes G φ (V2.decoration ℓ)).model 𝓘(ℝ, Fibre)
          (selectedEndChart M k ∘ (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
            (graphBranes G φ (V2.decoration ℓ)).embedding)) p₀).toLinearMap ∘ₗ
        (β₀.equivFun.symm : (Fin rk → ℝ) →ₗ[ℝ] _) = loopSideFrame M k true ∘ₗ Q ∧
      0 < LinearMap.det Q := by
  subst hℓ
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (XU k))
  let : IsManifold (graphBranes G φ (V2.decoration (XU k))).model ∞
    (graphBranes G φ (V2.decoration (XU k))).carrier := hB.1
  let : IsManifold (graphBranes G φ (V2.decoration (XU k))).model 1
    (graphBranes G φ (V2.decoration (XU k))).carrier := IsManifold.of_le (n := ∞) (by simp)
  let : (graphBranes G φ (V2.decoration (XU k))).model.Boundaryless := graphBranes_model_boundaryless G φ _
  let : Nonempty (Fin rk) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hH := selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X k
  have hg := (selectedEndChord_spec M k).1
  have h₁ := (selectedEndChord_spec M k).2.2.2.1
  have hFeq : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
      (graphBranes G φ (V2.decoration (XU k))).embedding = braneUpperMoved G φ (XL k) (XU k) :=
    funext fun y ↦ Centre.chordFlow_congr_hamiltonian' _ _ hH 1 0 _
  have hF01 : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 0 1 =
      chordFlow (roundGraphHeightPairData G φ (XL k) (XU k)) 0 1 :=
    funext (Centre.chordFlow_congr_hamiltonian' _ _ hH 0 1)
  have hp₀' : braneUpperMoved G φ (XL k) (XU k) p₀ = c chordStart := by
    rw [← hFeq]
    exact hp₀
  rw [hFeq] at hc ⊢
  have hU := chordFlowReverse_lagrangianEmbedding (roundGraphHeightPairData G φ (XL k) (XU k)) σ hB.2.1 1
  have hP : (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (range (braneUpperMoved G φ (XL k) (XU k))) (selectedEndModel M k).c.upperPlane := by
    rw [chordFlowReverse_range (roundGraphHeightPairData G φ (XL k) (XU k)) σ
      (graphBranes G φ (V2.decoration (XU k))).embedding]
    change (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (chordFlow (roundGraphHeightPairData G φ (XL k) (XU k)) 0 1 ⁻¹'
        (graphBranes G φ (V2.decoration (XU k))).support) _
    rw [graphBranes_support, ← hF01]
    exact h₁
  set q₁ := braneUpperParam G φ (FloerGeometry.stripDataAtEnd (Base) X k) hH (selectedEndChord M k)
  have himg := braneUpperParam_image G φ (FloerGeometry.stripDataAtEnd (Base) X k) hH (selectedEndChord M k)
  have hq₁ : braneUpperMoved G φ (XL k) (XU k) q₁ = c chordFinish := himg.trans hc1.symm
  set b₁ := graphBraneChordPositiveBasis G φ (V2.decoration (XU k)) q₁
  have hb₁ : b₁.orientation = (graphBraneChordOrientation G φ (V2.decoration (XU k))).orientationAt q₁ := by
    rw [graphBraneChordPositiveBasis_orientation G φ (V2.decoration (XU k)) q₁]
    rfl
  have hβ₀' : β₀.orientation = (graphBraneChordOrientation G φ (V2.decoration (XU k))).orientationAt p₀ := by
    unfold graphBraneChordFibreOrientation at hβ₀
    exact hβ₀
  obtain ⟨Q, hQ, hdet⟩ := chartFrame_pos_of_path (graphBraneChordOrientation G φ (V2.decoration (XU k)))
    hU.isSmoothEmbedding hP c hc hsrc (q₁ := q₁) hq₁ b₁ hb₁ (p₀ := p₀) hp₀' β₀ hβ₀'
  refine ⟨Q, ?_, hdet⟩
  rw [hQ]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  have hemb := (hU.isImmersion.contMDiff q₁).mdifferentiableAt (x := q₁) (by simp)
  have hsrc₁ : braneUpperMoved G φ (XL k) (XU k) q₁ ∈ (selectedEndChart M k).source := hq₁ ▸ hsrc _
  have hψ := (selectedEndChart M k).mdifferentiableAt (by simp) hsrc₁
  have hL : ∀ y, (mfderiv (graphBranes G φ (V2.decoration (XU k))).model 𝓘(ℝ, Fibre)
      (selectedEndChart M k ∘ braneUpperMoved G φ (XL k) (XU k)) q₁ y : Fibre) =
        partialChartFrame (selectedEndChart M k) _ hg
          (mfderiv (graphBranes G φ (V2.decoration (XU k))).model Iₛ
            (braneUpperMoved G φ (XL k) (XU k)) q₁ y) := by
    intro y
    rw [mfderiv_comp q₁ hψ hemb]
    change mfderiv Iₛ 𝓘(ℝ, Fibre) (selectedEndChart M k) (braneUpperMoved G φ (XL k) (XU k) q₁)
      (mfderiv (graphBranes G φ (V2.decoration (XU k))).model Iₛ
        (braneUpperMoved G φ (XL k) (XU k)) q₁ y) = _
    rw [mfderiv_congr_point ((selectedEndChart M k) : Pt → Fibre) himg,
      ← partialChartFrame_toContinuousLinearMap (selectedEndChart M k) _ hg]
    rfl
  have hR : loopSideFrame M k true v = partialChartFrame (selectedEndChart M k) _ hg
      (mfderiv (graphBranes G φ (V2.decoration (XU k))).model Iₛ
        (braneUpperMoved G φ (XL k) (XU k)) q₁ (b₁.equivFun.symm v)) := by
    simp only [loopSideFrame, ↓reduceIte, basisFrame, loopUpperBasis, braneUpperBasis,
      Basis.map_equivFun, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply, Submodule.subtype_apply]
    rfl
  change (mfderiv (graphBranes G φ (V2.decoration (XU k))).model 𝓘(ℝ, Fibre)
      (selectedEndChart M k ∘ braneUpperMoved G φ (XL k) (XU k)) q₁
        (b₁.equivFun.symm v) : Fibre) = _
  exact (hL _).trans hR.symm

/-! ### Chart segments to the chord: the path is not needed, only a point in a chart ball -/

/-- **A chart segment**: a point of `S` in the source whose chart image lies in a ball inside the target is joined to
the chart centre by a path in `S` ∩ source (the preimage of the segment in the linear plane `P`). -/
theorem chordEnd_chartSegment {Mf V : Type*} [TopologicalSpace Mf] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph Mf V) {S : Set Mf} {P : Submodule ℝ V} (hP : e.IsImage S P)
    {x₀ x₁ : Mf} (hx₀S : x₀ ∈ S) (hx₀ : x₀ ∈ e.source) (hx₁ : x₁ ∈ e.source) (h₁ : e x₁ = 0)
    {r : ℝ} (hr : Metric.ball (0 : V) r ⊆ e.target) (hx₀r : e x₀ ∈ Metric.ball (0 : V) r) :
    ∃ c : C(ChordInterval, Mf), c chordStart = x₀ ∧ c chordFinish = x₁ ∧ ∀ t, c t ∈ S ∧ c t ∈ e.source := by
  set y := e x₀ with hy
  have hseg : ∀ t : ChordInterval, (1 - (t : ℝ)) • y ∈ Metric.ball (0 : V) r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right] at hx₀r ⊢
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
    rw [norm_smul, Real.norm_of_nonneg ht0]
    calc (1 - (t : ℝ)) * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ < r := by rw [one_mul]; exact hx₀r
  have hyP : y ∈ (P : Set V) := (hP.apply_mem_iff hx₀).2 hx₀S
  have hcont : Continuous fun t : ChordInterval ↦ e.symm ((1 - (t : ℝ)) • y) :=
    e.continuousOn_symm.comp_continuous ((continuous_const.sub continuous_subtype_val).smul continuous_const)
      fun t ↦ hr (hseg t)
  refine ⟨⟨fun t ↦ e.symm ((1 - (t : ℝ)) • y), hcont⟩, ?_, ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · change e.symm ((1 - (0 : ℝ)) • y) = x₀
    rw [sub_zero, one_smul, hy, e.left_inv hx₀]
  · change e.symm ((1 - (1 : ℝ)) • y) = x₁
    rw [sub_self, zero_smul, ← h₁, e.left_inv hx₁]
  · exact (hP.symm_apply_mem_iff (hr (hseg t))).2 (P.smul_mem _ hyP)
  · exact e.map_target (hr (hseg t))

/-- **Lower chord end, point version**: a positively oriented lower brane basis at a point whose chart image lies in a
ball inside the chart target. -/
theorem chordEnd_lower_point_pos [Nonempty Dt] (k : Fin (n + 1)) {ℓ : Label} (hℓ : ℓ = XL k) {r : ℝ}
    (hr : Metric.ball (0 : Fibre) r ⊆ (selectedEndChart M k).target)
    {p₀ : (graphBranes G φ (V2.decoration ℓ)).carrier}
    (hs : (graphBranes G φ (V2.decoration ℓ)).embedding p₀ ∈ (selectedEndChart M k).source)
    (hb : selectedEndChart M k ((graphBranes G φ (V2.decoration ℓ)).embedding p₀) ∈ Metric.ball (0 : Fibre) r)
    (β₀ : Basis (Fin rk) ℝ (TangentSpace (graphBranes G φ (V2.decoration ℓ)).model p₀))
    (hβ₀ : β₀.orientation = graphBraneChordFibreOrientation G φ (V2.decoration ℓ) p₀) :
    ∃ Q : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (mfderiv (graphBranes G φ (V2.decoration ℓ)).model 𝓘(ℝ, Fibre)
          (selectedEndChart M k ∘ (graphBranes G φ (V2.decoration ℓ)).embedding) p₀).toLinearMap ∘ₗ
        (β₀.equivFun.symm : (Fin rk → ℝ) →ₗ[ℝ] _) = loopSideFrame M k false ∘ₗ Q ∧
      0 < LinearMap.det Q := by
  subst hℓ
  have h₀ := (selectedEndChord_spec M k).2.2.1
  have hP : (selectedEndChart M k).toOpenPartialHomeomorph.IsImage (range (graphBranes G φ (V2.decoration (XL k))).embedding)
      (selectedEndModel M k).c.lowerPlane := by
    change (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (graphBranes G φ (V2.decoration (XL k))).support _
    rw [graphBranes_support]
    exact h₀
  obtain ⟨c, hc0, hc1, hc⟩ := chordEnd_chartSegment (selectedEndChart M k).toOpenPartialHomeomorph hP
    (mem_range_self p₀) hs (selectedEndChord_spec M k).1 (by simpa using (selectedEndChord_spec M k).2.1) hr
    (by simpa using hb)
  exact chordEnd_lower_pos M k rfl c (fun t ↦ (hc t).1) (fun t ↦ (hc t).2) hc1 hc0.symm β₀ hβ₀

/-- **Upper chord end, point version**: a positively oriented upper brane basis at a point whose moved image lies in
the chart source with chart image in a ball inside the chart target. -/
theorem chordEnd_upper_point_pos [Nonempty Dt] (k : Fin (n + 1)) {ℓ : Label} (hℓ : ℓ = XU k) {r : ℝ}
    (hr : Metric.ball (0 : Fibre) r ⊆ (selectedEndChart M k).target)
    {p₀ : (graphBranes G φ (V2.decoration ℓ)).carrier}
    (hs : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0
      ((graphBranes G φ (V2.decoration ℓ)).embedding p₀) ∈ (selectedEndChart M k).source)
    (hb : selectedEndChart M k (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0
      ((graphBranes G φ (V2.decoration ℓ)).embedding p₀)) ∈ Metric.ball (0 : Fibre) r)
    (β₀ : Basis (Fin rk) ℝ (TangentSpace (graphBranes G φ (V2.decoration ℓ)).model p₀))
    (hβ₀ : β₀.orientation = graphBraneChordFibreOrientation G φ (V2.decoration ℓ) p₀) :
    ∃ Q : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      (mfderiv (graphBranes G φ (V2.decoration ℓ)).model 𝓘(ℝ, Fibre)
          (selectedEndChart M k ∘ (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
            (graphBranes G φ (V2.decoration ℓ)).embedding)) p₀).toLinearMap ∘ₗ
        (β₀.equivFun.symm : (Fin rk → ℝ) →ₗ[ℝ] _) = loopSideFrame M k true ∘ₗ Q ∧
      0 < LinearMap.det Q := by
  subst hℓ
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (XU k))
  have hH := selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X k
  have h₁ := (selectedEndChord_spec M k).2.2.2.1
  have hFeq : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
      (graphBranes G φ (V2.decoration (XU k))).embedding = braneUpperMoved G φ (XL k) (XU k) :=
    funext fun y ↦ Centre.chordFlow_congr_hamiltonian' _ _ hH 1 0 _
  have hF01 : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 0 1 =
      chordFlow (roundGraphHeightPairData G φ (XL k) (XU k)) 0 1 :=
    funext (Centre.chordFlow_congr_hamiltonian' _ _ hH 0 1)
  have hP : (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (range (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) 1 0 ∘
        (graphBranes G φ (V2.decoration (XU k))).embedding)) (selectedEndModel M k).c.upperPlane := by
    rw [hFeq, chordFlowReverse_range (roundGraphHeightPairData G φ (XL k) (XU k)) σ
      (graphBranes G φ (V2.decoration (XU k))).embedding]
    change (selectedEndChart M k).toOpenPartialHomeomorph.IsImage
      (chordFlow (roundGraphHeightPairData G φ (XL k) (XU k)) 0 1 ⁻¹'
        (graphBranes G φ (V2.decoration (XU k))).support) _
    rw [graphBranes_support, ← hF01]
    exact h₁
  obtain ⟨c, hc0, hc1, hc⟩ := chordEnd_chartSegment (selectedEndChart M k).toOpenPartialHomeomorph hP
    (mem_range_self p₀) hs (selectedEndChord_spec M k).1 (by simpa using (selectedEndChord_spec M k).2.1) hr
    (by simpa using hb)
  exact chordEnd_upper_pos M k rfl c (fun t ↦ (hc t).1) (fun t ↦ (hc t).2) hc1 hc0.symm β₀ hβ₀

end JainFirst.Unconditional.Polygon.Caps.Degree
