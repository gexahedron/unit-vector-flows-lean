module

public import JainFirst.Floer.GraphDiscPiSection
public import Mathlib.Topology.Homeomorph.Lemmas
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiDomain

/-!
# The exact one-active-factor slice of a finite graph-disc completion

A product disc has one moving factor.  Its two source directions are
removed once, in that factor.  This file constructs the resulting bounded
source decomposition and the homeomorphism of its actual nonlinear zero
set, using the original raw-jet completion and original Lp residual.
No regularity or native recovery premise is hidden in these transports.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The selected active factor removes exactly the same two marked-source
coordinates as its factor slice; all other graph factors stay unsliced. -/
def graphDiscPiSlice (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) : W(graphDiscPiPlanes P) →L[ℝ] (ℝ × ℝ) :=
  σ.comp ((ContinuousLinearMap.proj a).comp
    (graphDiscPiDomainEquiv (p := p) P).toContinuousLinearMap)

/-- The native slice reads the original active raw jet. -/
@[simp] theorem graphDiscPiSlice_apply (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (x : W(graphDiscPiPlanes P)) :
    graphDiscPiSlice P a σ x = σ (graphDiscPiDomainEquiv P x a) := rfl

/-- Assemble the original raw source variables after separating the active
factor. This map is bounded in the original finite-product norms. -/
def graphDiscPiSeparate (P : ι → ℂ → Submodule ℝ E) (a : ι) :
    ((i : ι) → W(P i)) ≃L[ℝ] (W(P a) × ((i : {i // i ≠ a}) → W(P i.val))) where
  toLinearEquiv := {
    toEquiv := Equiv.piSplitAt a (fun i ↦ W(P i))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  continuous_toFun := (Homeomorph.piSplitAt a (fun i ↦ W(P i))).continuous
  continuous_invFun := (Homeomorph.piSplitAt a (fun i ↦ W(P i))).symm.continuous

/-- The actual graph-native source is decomposed into its active source
and the untouched inactive sources. -/
def graphDiscPiActiveDomainEquiv (P : ι → ℂ → Submodule ℝ E) (a : ι) :
    W(graphDiscPiPlanes P) ≃L[ℝ]
      (W(P a) × ((i : {i // i ≠ a}) → W(P i.val))) :=
  (graphDiscPiDomainEquiv P).trans (graphDiscPiSeparate P a)

/-- The kernel of the one active source slice has the original inherited
Banach topology, with every inactive factor completely unrestricted. -/
def graphDiscPiSliceEquiv (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) :
    (graphDiscPiSlice P a σ).ker ≃L[ℝ]
      (σ.ker × ((i : {i // i ≠ a}) → W(P i.val))) := by
  let G := graphDiscPiActiveDomainEquiv (p := p) P a
  let S := (graphDiscPiSlice P a σ).ker
  let c := G.toContinuousLinearMap.comp S.subtypeL
  let fst := ((ContinuousLinearMap.fst ℝ _ _).comp c).codRestrict σ.ker
    (fun x ↦ x.property)
  let snd := (ContinuousLinearMap.snd ℝ _ _).comp c
  let j := σ.ker.subtypeL.prodMap
    (ContinuousLinearMap.id ℝ ((i : {i // i ≠ a}) → W(P i.val)))
  let r := (G.symm.toContinuousLinearMap.comp j).codRestrict S (by
    intro x
    change σ (G (G.symm (x.1.val, x.2))).1 = 0
    rw [G.apply_symm_apply]
    exact x.1.property)
  refine ContinuousLinearEquiv.equivOfInverse (fst.prod snd) r ?_ ?_
  · intro x
    exact Subtype.ext (G.symm_apply_apply x.val)
  · intro x
    have h := G.apply_symm_apply (x.1.val, x.2)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · change (G (G.symm (x.1.val, x.2))).2 = x.2
      exact congrArg Prod.snd h

/-- The sliced source equivalence retains every physical raw factor. -/
theorem graphDiscPiSliceEquiv_val (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (x : (graphDiscPiSlice P a σ).ker) :
    let y := graphDiscPiSliceEquiv P a σ x
    (y.1.val, y.2) = graphDiscPiActiveDomainEquiv P a x.val := rfl

/-- Vanishing of the actual graph-valued Lp residual is exactly the
simultaneous vanishing of every original factor residual. -/
theorem graphDiscPiResidual_eq_zero (P : ι → ℂ → Submodule ℝ E)
    (f : (i : ι) → W(P i) → Lp E p μ) (x : W(graphDiscPiPlanes P)) :
    graphDiscPiResidual P f x = 0 ↔
      ∀ i, f i (graphDiscPiDomainEquiv P x i) = 0 := by
  let H := graphDiscPiLpEquiv (ι := ι) (E := E) (p := p) μ
  change H.symm (fun i ↦ f i (graphDiscPiDomainEquiv P x i)) = 0 ↔ _
  rw [← H.symm.map_zero, H.symm.injective.eq_iff]
  exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

/-- Separate the active native slice zeros from the unsliced nonlinear
zeros of all inactive factors. Both sides use their original subspace
topologies, and no new solutions are introduced. -/
def graphDiscPiSlicedZeroHomeomorph (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (f : (i : ι) → W(P i) → Lp E p μ) :
    {x : (graphDiscPiSlice P a σ).ker // graphDiscPiResidual P f x.val = 0} ≃ₜ
      ({x : σ.ker // f a x.val = 0} ×
        ((i : {i // i ≠ a}) → {x : W(P i.val) // f i.val x = 0})) := by
  let G := graphDiscPiSliceEquiv (p := p) P a σ
  have he (x : (graphDiscPiSlice P a σ).ker) :
      graphDiscPiResidual P f x.val = 0 ↔
        f a (G x).1.val = 0 ∧ ∀ i : {i // i ≠ a}, f i.val ((G x).2 i) = 0 := by
    rw [graphDiscPiResidual_eq_zero]
    constructor
    · intro h
      exact ⟨h a, fun i ↦ h i.val⟩
    · rintro ⟨ha, hi⟩ i
      by_cases h : i = a
      · subst i
        exact ha
      · exact hi ⟨i, h⟩
  let value := fun y : ({x : σ.ker // f a x.val = 0} ×
      ((i : {i // i ≠ a}) → {x : W(P i.val) // f i.val x = 0})) ↦
    (y.1.val, fun i ↦ (y.2 i).val)
  have hv : Continuous value := continuous_fst.subtype_val.prodMk
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_snd).subtype_val)
  have hinv (y) : graphDiscPiResidual P f (G.symm (value y)).val = 0 := by
    apply (he _).2
    rw [G.apply_symm_apply]
    exact ⟨y.1.property, fun i ↦ (y.2 i).property⟩
  refine {
    toFun := fun x ↦ (⟨(G x.val).1, ((he x.val).1 x.property).1⟩,
      fun i ↦ ⟨(G x.val).2 i, ((he x.val).1 x.property).2 i⟩)
    invFun := fun y ↦ ⟨G.symm (value y), hinv y⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := (G.symm.continuous.comp hv).subtype_mk hinv }
  · intro x
    exact Subtype.ext (G.symm_apply_apply x.val)
  · intro y
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (G.apply_symm_apply (value y))
    · funext i
      apply Subtype.ext
      exact congrArg (fun z ↦ z.2 i) (G.apply_symm_apply (value y))
  · exact ((G.continuous.comp continuous_subtype_val).fst.subtype_mk _).prodMk
      (continuous_pi fun i ↦
        ((continuous_apply i).comp (G.continuous.comp continuous_subtype_val).snd).subtype_mk _)

/-- The zero-set homeomorphism reads the original active and inactive
completed vectors, not abstract parameters chosen from another chart. -/
theorem graphDiscPiSlicedZeroHomeomorph_val (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (σ : W(P a) →L[ℝ] (ℝ × ℝ)) (f : (i : ι) → W(P i) → Lp E p μ)
    (x : {x : (graphDiscPiSlice P a σ).ker // graphDiscPiResidual P f x.val = 0}) :
    let y := graphDiscPiSlicedZeroHomeomorph P a σ f x
    (y.1.val.val, fun i ↦ (y.2 i).val) = graphDiscPiActiveDomainEquiv P a x.val.val := rfl

end JainFirst.NativeInterface.V2
