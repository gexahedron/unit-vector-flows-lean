module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapSelected
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapCommutator

/-!
# The strip commutator `(2,4)` at the selected centre (node `linear-excision`, LE-4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): with
`D₂ = capOperator₂ M L γ` (the literal cap operators) and `D₄ = stripOperator₄ M` (`∂_s + J_k ∂_t`),
`Q.a₂₄ ∘ D₂ − D₄ ∘ R.a₂₄` is, on every end, the value term of the derivative of `cos θ` (supported in
`c.ρ k ≤ dep_k ≤ c.ρ k + 1`), hence compact.

* `stripCommutator₂₄_ae_zero`, `stripCommutator₂₄_ae_succ`: the a.e. formulas
  `q ↦ capStripValue (k = 0) (c.ρ k) J_k q (η (Rh.strip k q)).1`;
* **`stripCommutator₂₄_isCompact`** (hypothesis `h₂₄` of `index_add_of_excision`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

theorem ExcisionCut.one_le_ρ {M : SelectedLocalModel G φ a hn X d₀ x z u} (c : ExcisionCut M L)
    (k : Fin (n + 1)) : 1 ≤ c.ρ k := by linarith [c.four_lt k]

/-- **The strip commutator `(2,4)`, output end**: `q ↦ capStripValue true (c.ρ 0) J₀ q (η (Rh.strip 0 q)).1`. -/
theorem stripCommutator₂₄_ae_zero (v : capSourceSpace M L γ) :
    ((((stripA₂₄Y M c).comp (capOperator₂ M L γ) - (stripOperator₄ M).comp (stripA₂₄ M γ c)) v 0 :
        StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[μ] fun q ↦
      capStripValue true (c.ρ 0) ((selectedEndModel M 0).c.principal 0) q
        ((v.1 : selectedOutputCapW M L γ.out).val ((Rh).strip 0 q)).1 :=
  outputCapCommutator_ae (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
    (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn) (c.one_le_ρ 0) v.1

/-- **The strip commutator `(2,4)`, input end `j.succ`**. -/
theorem stripCommutator₂₄_ae_succ (v : capSourceSpace M L γ) (j : Fin n) :
    ((((stripA₂₄Y M c).comp (capOperator₂ M L γ) - (stripOperator₄ M).comp (stripA₂₄ M γ c)) v j.succ :
        StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[μ] fun q ↦
      capStripValue false (c.ρ j.succ) ((selectedEndModel M j.succ).c.principal 0) q
        ((v.2 j : selectedInputCapW M j.succ L (γ.inp j)).val ((Rh).strip j.succ q)).1 :=
  inputCapCommutator_ae (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ)
    (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀)
    (c.one_le_ρ j.succ) (v.2 j)

/-- **The strip commutator `(2,4)` is compact** (hypothesis `h₂₄` of `index_add_of_excision`). -/
theorem stripCommutator₂₄_isCompact :
    IsCompactOperator ⇑((stripA₂₄Y M c).comp (capOperator₂ M L γ) -
      (stripOperator₄ M).comp (stripA₂₄ M γ c) : capSourceSpace M L γ →L[ℝ] stripTargetSpace M) := by
  classical
  set K := ((stripA₂₄Y M c).comp (capOperator₂ M L γ) -
      (stripOperator₄ M).comp (stripA₂₄ M γ c) : capSourceSpace M L γ →L[ℝ] stripTargetSpace M)
  have hcomp : ∀ k : Fin (n + 1), IsCompactOperator
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k).comp K) := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have h := outputCapCommutator_isCompact (Rh) (selectedEndModel M 0).c γ.out (c.cap 0)
        (c.ρ_nonneg 0) (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn)
        (c.one_le_ρ 0)
      have heq : (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) 0).comp K =
          ((outputCapReadY (Rh) (c.cap 0) (c.ρ_nonneg 0) (selectedWeight_pos G φ).le
              (outputCapBase (G := G) (φ := φ) X d₀ hn)).comp
            (capOperator (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val _)
              (outputCapPlanes (Rh) γ.out L) ((selectedEndModel M 0).c.principal 0)) -
          (stripConstantPrincipal ((selectedEndModel M 0).c.principal 0) (δ⋆)
              (selectedEndModel M 0).c.planes 4).comp
            (outputCapReadX (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
              (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn))).comp
            (ContinuousLinearMap.fst ℝ _ _) := by
        exact ContinuousLinearMap.ext fun v ↦ rfl
      rw [heq]
      exact h.comp_clm _
    · have h := inputCapCommutator_isCompact (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ
        (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
        (inputCapBase (G := G) (φ := φ) X d₀) (c.one_le_ρ j.succ)
      have heq : (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) j.succ).comp K =
          ((inputCapReadY (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
              (inputCapBase (G := G) (φ := φ) X d₀)).comp
            (capOperator (inputCapSobolevData (Rh) j.succ L (δ⋆)) (inputCapDomain d₀.val)
              (inputCapPlanes (Rh) (γ.inp j) j.succ L) ((selectedEndModel M j.succ).c.principal 0)) -
          (stripConstantPrincipal ((selectedEndModel M j.succ).c.principal 0) (δ⋆)
              (selectedEndModel M j.succ).c.planes 4).comp
            (inputCapReadX (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ)
              (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀))).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
              (ContinuousLinearMap.snd ℝ _ _)) := by
        exact ContinuousLinearMap.ext fun v ↦ rfl
      rw [heq]
      exact h.comp_clm _
  have hK : K = ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) k).comp K := by
    exact ContinuousLinearMap.ext fun v ↦ rfl
  rw [hK]
  exact isCompactOperator_pi _ hcomp

end JainFirst.Unconditional.Polygon.Caps.Excision
