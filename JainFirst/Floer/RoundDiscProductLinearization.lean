module

public import JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# Cartesian product of the actual completed CR sections

The product is taken on the native three-slot completion and lands in the
literal product-valued Lp space. Both the uncut operator and the genuine
moving-factor marked slice have the direct-sum Fredholm indices. The zero
set of the sliced nonlinear equation has its actual subspace topology.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 155000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation:max "L(" E ")" => Lp E p μ
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q
local notation "H" => roundDiscProductLpEquiv (E := E) (F := F) (p := p) μ
local notation "D" => (ℝ × ℝ)

/-- Residual with the exact factorwise values in the literal product Lp space. -/
def roundDiscProductResidual (f : W(P) → L(E)) (g : W(Q) → L(F)) : W(R) → L(E × F) :=
  fun x ↦ (H).symm (f (G x).1, g (G x).2)

/-- The factorwise identity is an equality of representatives a.e. -/
theorem roundDiscProductResidual_ae (f : W(P) → L(E)) (g : W(Q) → L(F)) (x : W(R)) :
    roundDiscProductResidual f g x =ᵐ[μ] fun z ↦ (f (G x).1 z, g (G x).2 z) :=
  roundDiscProductLpJoinL_ae μ (f (G x).1, g (G x).2)

theorem roundDiscProductResidual_eq_zero (f : W(P) → L(E)) (g : W(Q) → L(F)) (x : W(R)) :
    roundDiscProductResidual f g x = 0 ↔ f (G x).1 = 0 ∧ g (G x).2 = 0 := by
  unfold roundDiscProductResidual
  rw [← (H).symm.map_zero, (H).symm.injective.eq_iff]
  exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h ↦ Prod.ext h.1 h.2⟩

/-- Direct sum of two derivatives on the original raw product carrier. -/
def roundDiscProductDerivative (a : W(P) →L[ℝ] L(E)) (b : W(Q) →L[ℝ] L(F)) : W(R) →L[ℝ] L(E × F) :=
  (H).symm.toContinuousLinearMap.comp ((a.prodMap b).comp (G).toContinuousLinearMap)

theorem roundDiscProductResidual_hasFDerivAt {f : W(P) → L(E)} {g : W(Q) → L(F)}
    {a : W(P) →L[ℝ] L(E)} {b : W(Q) →L[ℝ] L(F)} {x : W(R)}
    (ha : HasFDerivAt f a (G x).1) (hb : HasFDerivAt g b (G x).2) :
    HasFDerivAt (roundDiscProductResidual f g) (roundDiscProductDerivative a b) x := by
  have h := HasFDerivAt.prodMap (G x) ha hb
  exact (H).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (h.comp x (G).toContinuousLinearMap.hasFDerivAt)

theorem roundDiscProductResidual_contDiffOn {s : Set W(P)} {t : Set W(Q)}
    {f : W(P) → L(E)} {g : W(Q) → L(F)}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t) :
    ContDiffOn ℝ ∞ (roundDiscProductResidual f g) (G ⁻¹' (s ×ˢ t)) := by
  apply (H).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
  have ha : ContDiff ℝ ∞ (fun x : W(R) ↦ (G x).1) :=
    ((ContinuousLinearMap.fst ℝ W(P) W(Q)).comp (G).toContinuousLinearMap).contDiff
  have hb : ContDiff ℝ ∞ (fun x : W(R) ↦ (G x).2) :=
    ((ContinuousLinearMap.snd ℝ W(P) W(Q)).comp (G).toContinuousLinearMap).contDiff
  have hma : MapsTo (fun x : W(R) ↦ (G x).1) ((G) ⁻¹' (s ×ˢ t)) s := fun _ hx ↦ hx.1
  have hmb : MapsTo (fun x : W(R) ↦ (G x).2) ((G) ⁻¹' (s ×ˢ t)) t := fun _ hx ↦ hx.2
  exact (hf.comp ha.contDiffOn hma).prodMk (hg.comp hb.contDiffOn hmb)

/-- Only the moving factor carries the infinitesimal two-dimensional source slice. -/
def roundDiscProductSlice (σ : W(P) →L[ℝ] D) : W(R) →L[ℝ] D :=
  σ.comp ((ContinuousLinearMap.fst ℝ W(P) W(Q)).comp (G).toContinuousLinearMap)

/-- The exact kernel of the physical product slice, with no second slice. -/
def roundDiscProductSliceEquiv (σ : W(P) →L[ℝ] D) :
    (roundDiscProductSlice (Q := Q) σ).ker ≃L[ℝ] (σ.ker × W(Q)) := by
  let S := (roundDiscProductSlice (Q := Q) σ).ker
  let c : S →L[ℝ] (W(P) × W(Q)) := (G).toContinuousLinearMap.comp S.subtypeL
  let fst := ((ContinuousLinearMap.fst ℝ W(P) W(Q)).comp c).codRestrict σ.ker
    (fun x ↦ x.property)
  let snd := (ContinuousLinearMap.snd ℝ W(P) W(Q)).comp c
  let i : (σ.ker × W(Q)) →L[ℝ] (W(P) × W(Q)) := σ.ker.subtypeL.prodMap (ContinuousLinearMap.id ℝ _)
  let r := ((G).symm.toContinuousLinearMap.comp i).codRestrict S (by
    intro x
    change σ (G ((G).symm (x.1.val, x.2))).1 = 0
    rw [(G).apply_symm_apply]
    exact x.1.property)
  refine ContinuousLinearEquiv.equivOfInverse (fst.prod snd) r ?_ ?_
  · intro x
    exact Subtype.ext ((G).symm_apply_apply x.val)
  · intro x
    have h := (G).apply_symm_apply (x.1.val, x.2)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · change (G ((G).symm (x.1.val, x.2))).2 = x.2
      exact congrArg Prod.snd h

/-- The sliced coordinates have the same underlying completed jets. -/
theorem roundDiscProductSliceEquiv_val (σ : W(P) →L[ℝ] D) (x : (roundDiscProductSlice (Q := Q) σ).ker) :
    ((roundDiscProductSliceEquiv σ x).1.val, (roundDiscProductSliceEquiv σ x).2) = G x.val := rfl

end JainFirst.NativeInterface.V2
