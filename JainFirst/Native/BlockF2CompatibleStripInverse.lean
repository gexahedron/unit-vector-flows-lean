module

public import JainFirst.Native.BlockF2CompatibleHilbertFibre
public import JainFirst.Native.BlockF2WeightedStripInverse
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2CompatibleHilbertFibre
import all JainFirst.Native.BlockF2WeightedCoercivity
import all JainFirst.NativeInterface.V2.Strips

/-!
# The small-weight strip inverse in the original finite-dimensional norm

The compatible Hilbert renorming induces exact continuous linear equivalences
of the raw weighted Sobolev domain and the equation target.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V} {form : SymplecticForm V}

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- The constant strip differential on a finite-dimensional normed space with
a compatible symplectic structure is invertible at sufficiently small two-ended weights. -/
theorem exists_smallWeight_stripConstantPrincipal_isInvertible
    (hc : form.Compatible J)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ planes 4).IsInvertible := by
  let A := CompatibleHilbertFibre.toHilbert hc
  let J' := CompatibleHilbertFibre.complexStructure hc
  let form' := CompatibleHilbertFibre.symplecticForm hc
  let F₀' := F₀.map A.toLinearMap
  let F₁' := F₁.map A.toLinearMap
  let P := planes
  let Q := fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁' F₀'
  have h₀' : form'.IsLagrangian F₀' := by
    change (form.transport (CompatibleHilbertFibre.linearEquiv hc)).IsLagrangian
      (F₀.map (CompatibleHilbertFibre.linearEquiv hc).toLinearMap)
    exact h₀.map_transport
  have h₁' : form'.IsLagrangian F₁' := by
    change (form.transport (CompatibleHilbertFibre.linearEquiv hc)).IsLagrangian
      (F₁.map (CompatibleHilbertFibre.linearEquiv hc).toLinearMap)
    exact h₁.map_transport
  have htrans' : Disjoint F₀' F₁' := Submodule.disjoint_map A.injective htrans
  have hJ (v : V) : A (J.toLinearMap.toContinuousLinearMap v) =
      J'.toLinearMap.toContinuousLinearMap (A v) := by
    let e := CompatibleHilbertFibre.linearEquiv hc
    change e (J v) = (J.transport e) (e v)
    rw [AlmostComplexStructure.transport_apply, LinearEquiv.symm_apply_apply]
  have hQ (side : Bool) (s : ℝ) : Q side s = (P side s).map A.toLinearMap := by
    cases side <;> rfl
  have hA (side : Bool) (s : ℝ) : MapsTo A (P side s) (Q side s) := by
    rw [hQ side s]
    intro v hv
    exact ⟨v, hv, rfl⟩
  have hB (side : Bool) (s : ℝ) : MapsTo A.symm (Q side s) (P side s) := by
    rw [hQ side s]
    rintro _ ⟨v, hv, rfl⟩
    change A.symm (A v) ∈ P side s
    rwa [A.symm_apply_apply]
  obtain ⟨ε, hε, hInv⟩ := exists_smallWeight_nativeConstantStripDbarFourWeighted_isInvertible
    (fun v w ↦ (CompatibleHilbertFibre.inner_eq_symplecticForm hc v w).symm) h₀' h₁' htrans'
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨S, hS⟩ := hInv δ hδ
  have heq : nativeConstantStripDbarFourWeighted F₀' F₁' J' δ =
      stripConstantPrincipal J'.toLinearMap.toContinuousLinearMap δ Q 4 := by
    ext1 x
    apply Lp.ext
    exact (nativeConstantStripDbarFourWeighted_ae F₀' F₁' J' δ x).trans
      (stripConstantPrincipal_ae J'.toLinearMap.toContinuousLinearMap δ Q 4 x).symm
  rw [heq] at hS
  let G := stripFibreTransport A δ P Q hA hB 4
  let T := stripFibreTargetTransport A 4
  refine ⟨G.trans (S.trans T.symm), ?_⟩
  ext1 x
  change T.symm (S (G x)) = stripConstantPrincipal J.toLinearMap.toContinuousLinearMap δ P 4 x
  have hSx : S (G x) = stripConstantPrincipal J'.toLinearMap.toContinuousLinearMap δ Q 4 (G x) :=
    congrArg (fun L ↦ L (G x)) hS
  have hGx := congrArg (fun L ↦ L x) <|
    stripConstantPrincipal_fibreTransport A _ _ hJ δ P Q hA hB 4
  rw [hSx]
  exact T.symm_apply_eq.2 hGx

end JainFirst.Native.Slice.Block
