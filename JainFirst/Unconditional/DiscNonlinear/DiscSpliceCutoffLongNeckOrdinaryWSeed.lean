module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWSymbol
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCompactPrincipal
public import TauCeti.Topology.Algebra.Module.BilinearForm

/-! The nonzero brane direction exists on any actual ordinary face
of a nonempty graph. This is a test of that actual selected W row,
not of an auxiliary round disk or a reselection of the weight. -/

@[expose] public noncomputable section

open Function Manifold Matrix Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

section NativeCovector

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pair by Ω(v,Jw), using a nonzero actual Lagrangian direction v.
It vanishes on JΛ, and is strictly positive on v. -/
theorem exists_lagrangian_frozen_covector (Ω : SymplecticForm E)
    (J : AlmostComplexStructure E) (hJ : Ω.Tames J)
    (Λ : Submodule ℝ E) (hΛ : Ω.IsLagrangian Λ) {v : E} (hv : v ∈ Λ) (hn : v ≠ 0) :
    ∃ ℓ : E →L[ℝ] ℝ, 0 < ℓ v ∧ ∀ w ∈ Λ, ℓ (J w) = 0 := by
  let Ωc := Ω.toBilinForm.toContinuousBilinearMap
  let Jc : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E) J.toLinearMap
  let ℓ : E →L[ℝ] ℝ := (Ωc v).comp Jc
  refine ⟨ℓ, ?_, ?_⟩
  · change 0 < Ω v (J v)
    exact hJ v hn
  · intro w hw
    change Ω v (J (J w)) = 0
    rw [J.apply_apply]
    change Ω.toBilinForm v (-w) = 0
    rw [map_neg]
    exact neg_eq_zero.mpr (hΛ.symplecticForm_apply_eq_zero hv hw)

end Linear

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {S : Finset E} (u : MixedStageCompatibleCoreMap G S)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ω" => StripProductTransport.modelSymplecticForm (u.straightened axes)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatures G axes u T

/-- At the literal given attaching edge, the positive covector uses the
original finite-feature operator itself and its original rotating trace.
This supplies the frozen test seed, not convergence of the varying planes
or operators to that seed. -/
theorem exists_native_disc_attaching_covector
    (A : StripData (sphereProductForm D)) (side : Bool) (s : ℝ)
    {v : Fibre} (hv : v ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s)
    (hn : v ≠ 0) :
    let q := ((stripParameter s), if side then chordFinish else chordStart)
    let J := mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure
      ((χ q,(0,0)),0)
    (∀ w, J (J w) = -w) ∧
    ∃ ℓ : Fibre →L[ℝ] ℝ, 0 < ℓ v ∧
      ∀ w ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s, ℓ (J w) = 0 := by
  let q := ((stripParameter s), if side then chordFinish else chordStart)
  let J := mixedStageCompatibleCoreSpatialCompactCentreComplex G axes u T A q
  have hcompat : (Ω).Compatible J :=
    mixedStageCompatibleCoreSpatialCompactCentreComplex_compatible G axes u T A q
  have hΛ := mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ axes u T side s
  dsimp only
  rw [mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex G φ axes u T A q]
  exact ⟨fun w ↦ J.apply_apply w,
    exists_lagrangian_frozen_covector Ω J hcompat.tames _ hΛ hv hn⟩

end NativeCovector

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "side" => c.2.1
local notation "b" => c.2.2
local notation "hOne" => (show (0 : ℝ) < 1 by norm_num)
local notation "m₀" => ordinaryDiscFaceCore b 0 hOne
local notation "T₀" => ((W.ordinary s).frames c).transport 0 1 hOne

theorem exists_ordinaryW_frozen_nonzero_covector (hw : StageWeight G φ P δ)
    [Nonempty (Dart E)] :
    let J := ordinaryW_frozen_middle_principal s c
    let Λ := mixedStageCompatibleCoreSpatialPlanes G φ Aₓ m₀ T₀ side 1
    (∀ v, J (J v) = -v) ∧
      ∃ (v : Fibre) (ℓ : Fibre →L[ℝ] ℝ),
        0 < ℓ v ∧ ∀ w ∈ Λ, ℓ (J w) = 0 := by
  let Λ := mixedStageCompatibleCoreSpatialPlanes G φ Aₓ m₀ T₀ side 1
  have hΛ := mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ Aₓ m₀ T₀ side 1
  have hF : 0 < finrank ℝ Fibre := Module.finrank_pos_iff.mpr inferInstance
  have hdim : 2 * finrank ℝ Λ = finrank ℝ Fibre := hΛ.two_mul_finrank
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank ℝ Λ)
  have hNv : (v : Fibre) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hS : chordParameter (sideTime side) = if side then chordFinish else chordStart := by
    cases c.2.1 <;> simp [sideTime]
  have hSeed := ordinaryW_attaching_feature_far_eq W s c hw hOne
  change mixedStageCompatibleCoreSpatialFeatures G Aₓ m₀ T₀
    (stripParameter 1,chordParameter (sideTime side)) = frozenOrdinaryWFeature s c at hSeed
  rw [hS] at hSeed
  obtain ⟨hJ,ℓ,hl₀,hKill⟩ := exists_native_disc_attaching_covector
    G φ Aₓ m₀ T₀ (P.data s) side 1 v.property hNv
  change (∀ w, _ = -w) at hJ
  dsimp only at hJ hl₀ hKill ⊢
  rw [hSeed] at hJ hKill
  exact ⟨hJ,v,ℓ,hl₀,hKill⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_frozen_nonzero_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryW_frozen_nonzero_covector

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_lagrangian_frozen_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_lagrangian_frozen_covector

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_native_disc_attaching_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_native_disc_attaching_covector
