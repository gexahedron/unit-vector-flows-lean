module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergyReference
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph

/-!
# Uniform comparison with the original continuation energy

A single coefficient controls the graph density for every member of a
compact parameter family, on fixed compact source and physical carriers.
The original Hamiltonian remains in the physical graph structure and in
the continuation density. Only the equation at the point being estimated
is required, so translated local readings are included.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section RawEnergy

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {nativeForm : SmoothTwoForm J N}

/-- The local continuation equation identifies the original density with
its positive native longitudinal quadratic form. -/
theorem continuationRawDensity_eq_tame_pairing (D : ContinuationData nativeForm)
    {w : (ℝ × ℝ) → N} {z : ℝ × ℝ} (he : ContinuationEquationAt D w z) :
    continuationRawDensity D w z =
      nativeForm.eval₂ (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) J w z (1,0))
        (D.complexStructure.tangentEndomorphism (z,w z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J w z (1,0))) := by
  rw [continuationRawDensity_eq]
  have he' := (continuationEquationAt_iff D w z).1 he
  have hh := congrArg (D.complexStructure.tangentEndomorphism (z,w z)) he'
  rw [map_add, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    map_zero] at hh
  have ht : mfderiv 𝓘(ℝ, ℝ × ℝ) J w z (0,1) -
      nativeForm.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (w z) =
      D.complexStructure.tangentEndomorphism (z,w z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J w z (1,0)) := by
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh)).symm
  rw [ht]

theorem continuationRawDensity_nonneg (D : ContinuationData nativeForm)
    {w : (ℝ × ℝ) → N} {z : ℝ × ℝ} (he : ContinuationEquationAt D w z) :
    0 ≤ continuationRawDensity D w z := by
  rw [continuationRawDensity_eq_tame_pairing D he]
  by_cases hv : mfderiv 𝓘(ℝ, ℝ × ℝ) J w z (1,0) = 0
  · simp only [hv, SmoothBundleForm.eval₂_zero_left, le_refl]
  · exact (D.tame z (w z) _ hv).le

end RawEnergy

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ia" => 𝓘(ℝ, ℝ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "If" => ModelWithCorners.prod 𝓘(ℝ, R2) Ig
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

/-- The jointly smooth inverse gauge, with the auxiliary parameter dropped
after selecting the actual member. -/
def parameterInverseReadout (p : R2 × (R2 × M)) : R2 × M :=
  (parameterGauge W κ hκ p.1.1).symm p.2

theorem parameterInverseReadout_smooth :
    ContMDiff If Ig ∞ (parameterInverseReadout (F := F) W κ hκ) :=
  (parameterGauge_inverse_jointSmooth W κ hκ).comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- A frozen-parameter tangent is read by the literal spatial derivative
of the original inverse gauge, without any parameter-derivative error. -/
theorem parameterInverseReadout_mfderiv_vertical (a : R2) (p : R2 × M)
    (v : TangentSpace Ig p) :
    mfderiv If Ig (parameterInverseReadout W κ hκ) (a,p) (0,v) =
      mfderiv Ig Ig (parameterGauge W κ hκ a.1).symm p v := by
  let f : (R2 × M) → R2 × (R2 × M) := fun q ↦ (a,q)
  have hf : MDifferentiableAt Ig If f p :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hd : mfderiv Ig If f p v = (0,v) := by
    change mfderiv Ig If (fun q : R2 × M ↦ (a,id q)) p v = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    rfl
  have h := mfderiv_comp_apply p
    ((parameterInverseReadout_smooth W κ hκ).mdifferentiableAt (by simp)) hf v
  have he : parameterInverseReadout W κ hκ ∘ f =
      (parameterGauge W κ hκ a.1).symm := rfl
  rw [he, hd] at h
  exact h.symm

/-- Uniform compact domination for the actual parameter-dependent
pulled-back graph form, before a curve is chosen. -/
theorem exists_uniform_family_graph_pairing (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set ℝ} (hA : IsCompact A) {S : Set R2} (hS : IsCompact S)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ a ∈ A, ∀ p ∈ S ×ˢ K, ∀ v : TangentSpace Ig p,
      (SmoothForm.mpullback (parameterGauge W κ hκ a).symm
        (parameterGauge W κ hκ a).symm.contMDiff Ω).eval₂ p v
        (continuationPhysicalGraphACS hf (D.data a) p v) ≤
      C * ((v.1.1 ^ 2 + v.1.2 ^ 2) +
        (form).eval₂ p.2 v.2 ((D.data a).complexStructure.tangentEndomorphism p v.2)) := by
  let Q := parameterInverseReadout (F := F) W κ hκ
  let Ωp : SmoothTwoForm If (R2 × (R2 × M)) :=
    SmoothForm.mpullback Q (parameterInverseReadout_smooth W κ hκ) Ω
  let J := frozenFamilyStructure (physicalGraphFamily hf D)
  let Ap : Set R2 := (fun a : ℝ ↦ (a,0)) '' A
  have hAp : IsCompact Ap := hA.image (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC,hm⟩ := exists_uniform_family_quadratic_bound hf D Ωp J
    (hAp.prod (hS.prod hK))
  refine ⟨C,hC,?_⟩
  intro a ha p hp v
  have hp' : ((a,0),p) ∈ Ap ×ˢ (S ×ˢ K) := ⟨⟨a,ha,rfl⟩,hp⟩
  have h := hm ((a,0),p) hp' v
  have hJ : J ((a,0),p) (0,v) =
      (0,continuationPhysicalGraphACS hf (D.data a) p v) := by
    refine (frozenFamilyStructure_apply (physicalGraphFamily hf D)
      ((a,0),p) (0 : R2) v).trans ?_
    exact Prod.ext (Prod.ext neg_zero rfl) (physicalGraphFamily_apply hf D ((a,0),p) v)
  rw [hJ] at h
  change Ωp.eval₂ ((a,0),p) (0,v)
      (0,continuationPhysicalGraphACS hf (D.data a) p v) ≤ _ at h
  erw [SmoothForm.eval₂_mpullback, parameterInverseReadout_mfderiv_vertical,
    parameterInverseReadout_mfderiv_vertical] at h
  erw [SmoothForm.eval₂_mpullback]
  exact h

/-- The uniform graph-area bound for a raw local solution. The constants
are chosen before the parameter and curve, and the density on the right is
exactly that of the original member of the given smooth continuation family. -/
theorem exists_uniform_family_graph_density_le (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set ℝ} (hA : IsCompact A) {S : Set R2} (hS : IsCompact S)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ a ∈ A, ∀ (w : R2 → M) (z : R2),
      MDifferentiableAt Ib I w z → ContinuationEquationAt (D.data a) w z →
      z ∈ S → w z ∈ K →
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (parameterStraightenedGraph W κ hκ a w) z ≤
      C * (1 + continuationRawDensity (D.data a) w z) := by
  obtain ⟨C,hC,hm⟩ := exists_uniform_family_graph_pairing W κ hκ hf D Ω hA hS hK
  refine ⟨C,hC,?_⟩
  intro a ha w z hw he hzS hwK
  let G := parameterGauge (F := F) W κ hκ a
  let Ωa : SmoothTwoForm Ig (R2 × M) := SmoothForm.mpullback G.symm G.symm.contMDiff Ω
  let v : R2 → R2 × M := fun q ↦ (q,w q)
  let g := parameterStraightenedGraph W κ hκ a w
  have hv : MDifferentiableAt Ib Ig v z := mdifferentiableAt_id.prodMk hw
  have hd (b : R2) : mfderiv Ib Ig g z b =
      mfderiv Ig Ig G.symm (v z) (mfderiv Ib Ig v z b) :=
    mfderiv_comp_apply z (G.symm.contMDiff.mdifferentiableAt (by simp)) hv b
  have hdp (b : R2) : mfderiv Ib Ig v z b = (b,mfderiv Ib I w z b) := by
    change mfderiv Ib Ig (fun q ↦ (id q,w q)) z b = _
    erw [mfderiv_prodMk mdifferentiableAt_id hw, mfderiv_id]
    rfl
  have hEq := raw_physical_graph_equation hf (D.data a) hw he
  rw [isComplexLinearMap_stdComplexLine_iff] at hEq
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hEq
  have hmb := hm a ha (v z) ⟨hzS,hwK⟩ (mfderiv Ib Ig v z (1,0))
  have hnative : continuationRawDensity (D.data a) w z =
      (form).eval₂ (w z) (mfderiv Ib I w z (1,0))
        ((D.data a).complexStructure.tangentEndomorphism (v z)
          (mfderiv Ib I w z (1,0))) :=
    continuationRawDensity_eq_tame_pairing (D.data a) he
  change Ω.floerEnergyDensity _ _ g z ≤ _
  rw [SmoothTwoForm.floerEnergyDensity_zero, stdComplexLineReal_eq, stdComplexLineImag_eq]
  change Ω.eval₂ (G.symm (v z)) (mfderiv Ib Ig g z (1,0))
    (mfderiv Ib Ig g z (0,1)) ≤ _
  erw [hd (1,0),hd (0,1)]
  have hre :
      Ω.eval₂ (G.symm (v z))
        (mfderiv Ig Ig G.symm (v z) (mfderiv Ib Ig v z (1,0)))
        (mfderiv Ig Ig G.symm (v z) (mfderiv Ib Ig v z (0,1))) =
      Ωa.eval₂ (v z) (mfderiv Ib Ig v z (1,0)) (mfderiv Ib Ig v z (0,1)) := by
    erw [SmoothForm.eval₂_mpullback]
  erw [hre, hEq]
  refine hmb.trans_eq ?_
  erw [hdp, ← hnative]
  norm_num

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
