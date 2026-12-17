module

public import JainFirst.Pairwise.NativeCylindricalTraceCharacters
public import JainFirst.Pairwise.SphereEndHamiltonianIdentification
public import JainFirst.AntidiagonalRelative
import all JainFirst.AntidiagonalRelative
import all JainFirst.EquatorRelativeArea
import all JainFirst.EquatorTorusHomology

/-!
# Actual sphere-end pair maps for the cylindrical trace

The incoming antidiagonal and the complete outgoing sphere, including its
polar points, are mapped into literal horizontal ends of the trace. The
outgoing parameterization is the actual composition of the native Hamiltonian
flows, not a separately supplied equivalence of relative homology groups.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti Topology
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "N" => (UnitSphere × UnitSphere)
local notation "M" => (ℂ × N)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- A bound beyond which all three literal horizontal ends have their product form. -/
def cylindricalTraceEndBound {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : ℝ :=
  (cylindricalTrace_cylindrical_ends hR (by linarith)).choose

private theorem traceEndBound_spec {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    let C := cylindricalTraceEndBound hR hsmall
    0 < C ∧
      (∀ p : M, p.1.re < -C → (p ∈ cylindricalTrace hR ↔
        (p.1.im = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0) ∨
        (p.1.im = 8 * R * horizontalTraceRotation.im ∧ p.2.1 = -p.2.2))) ∧
      (∀ p : M, C < p.1.re → (p ∈ cylindricalTrace hR ↔
        p.1.im = -4 * R * horizontalTraceRotation.im ∧ p.2 ∈ nativeSmoothedSurgerySphere R)) :=
  (cylindricalTrace_cylindrical_ends hR (by linarith)).choose_spec

/-- The planar coordinate of the literal antidiagonal incoming slice. -/
def cylindricalTraceSphereIncomingPlanar {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : ℂ :=
  ⟨-cylindricalTraceEndBound hR hsmall - 1, 8 * R * horizontalTraceRotation.im⟩

/-- The planar coordinate of the literal outgoing slice. -/
def cylindricalTraceSphereOutgoingPlanar {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : ℂ :=
  ⟨cylindricalTraceEndBound hR hsmall + 1, -4 * R * horizontalTraceRotation.im⟩

/-- Insertion into a fixed plane slice of the native ambient manifold. -/
def cylindricalTraceSphereSlice (z : ℂ) : C(N, M) :=
  ⟨fun p ↦ (z, p), continuous_const.prodMk continuous_id⟩

/-- The incoming sphere, with its original sphere parameter, maps into the actual trace. -/
def cylindricalTraceIncomingSpherePairMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    antidiagonalPair ⟶ cylindricalTracePair hR :=
  TopPair.ofHom (X := antidiagonalPair) (Y := cylindricalTracePair hR)
    (TopCat.ofHom (cylindricalTraceSphereSlice (cylindricalTraceSphereIncomingPlanar hR hsmall)))
    (TopCat.ofHom ⟨fun p : UnitSphere ↦ (⟨(cylindricalTraceSphereIncomingPlanar hR hsmall, p, -p), by
      apply ((traceEndBound_spec hR hsmall).2.1 _ (by
        change -cylindricalTraceEndBound hR hsmall - 1 < -cylindricalTraceEndBound hR hsmall
        linarith)).2
      exact Or.inr ⟨rfl, by simp⟩⟩ : cylindricalTrace hR), by fun_prop⟩)
    (by ext; rfl)

/-- The literal full outgoing sphere pair, not just its nonpolar chart. -/
abbrev nativeOutgoingSpherePair (R : ℝ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of N) (nativeSmoothedSurgerySphere R)

/-- The literal completed outgoing sphere maps into the actual cylindrical trace. -/
def cylindricalTraceOutgoingSpherePairMap {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    nativeOutgoingSpherePair R ⟶ cylindricalTracePair hR :=
  TopPair.ofHom (X := nativeOutgoingSpherePair R) (Y := cylindricalTracePair hR)
    (TopCat.ofHom (cylindricalTraceSphereSlice (cylindricalTraceSphereOutgoingPlanar hR hsmall)))
    (TopCat.ofHom ⟨fun p : nativeSmoothedSurgerySphere R ↦
      (⟨(cylindricalTraceSphereOutgoingPlanar hR hsmall, p.val), by
      apply ((traceEndBound_spec hR hsmall).2.2 _ (by
        change cylindricalTraceEndBound hR hsmall < cylindricalTraceEndBound hR hsmall + 1
        linarith)).2
      exact ⟨rfl, p.property⟩⟩ : cylindricalTrace hR), by fun_prop⟩)
    (by ext; rfl)

/-- The actual smooth Hamiltonian composite used to identify the outgoing sphere. -/
def nativeSphereEndHomeomorph {R : ℝ} (D : SphereEndShearData R) : N ≃ₜ N :=
  ((edgeHamiltonianTimeDiffeomorph (nativeSphereEndRotationHamiltonian D)
    (contMDiff_nativeSphereEndRotationHamiltonian D) 1).trans
    (edgeHamiltonianTimeDiffeomorph (nativeSphereEndShearHamiltonian D.angularParameter D.scale)
      (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale) (-1))).toHomeomorph

@[simp] theorem nativeSphereEndHomeomorph_apply {R : ℝ} (D : SphereEndShearData R) (p : N) :
    nativeSphereEndHomeomorph D p = nativeSphereEndShearFlow D.angularParameter D.scale (-1)
      (nativeSphereEndRotationFlow D 1 p) := rfl

/-- Choose only the already constructed actual Hamiltonian data. -/
def nativeTraceSphereEndData {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) : SphereEndShearData R :=
  (nativeSphereEndHamiltonianIdentification hR (by linarith)).choose

theorem nativeTraceSphereEndData_image {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall) '' {p : N | p.1 = -p.2} =
      nativeSmoothedSurgerySphere R :=
  (nativeSphereEndHamiltonianIdentification hR (by linarith)).choose_spec

/-- The actual Hamiltonian composite restricts to an isomorphism from the
parameterized incoming antidiagonal pair to the literal outgoing sphere pair. -/
def nativeTraceSphereEndPairIso {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    antidiagonalPair ≅ nativeOutgoingSpherePair R := by
  let h := nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)
  let hb : UnitSphere ≃ₜ nativeSmoothedSurgerySphere R :=
    { toFun := fun p ↦ ⟨h (p, -p), by
        rw [← nativeTraceSphereEndData_image hR hsmall]
        exact ⟨(p, -p), by simp, rfl⟩⟩
      invFun := fun p ↦ (h.symm p.val).1
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by
        apply Subtype.ext
        have hp : h.symm p.val ∈ {p : N | p.1 = -p.2} := by
          have hmem : (p.val : N) ∈ h '' {p : N | p.1 = -p.2} :=
            (nativeTraceSphereEndData_image hR hsmall).symm ▸ p.property
          obtain ⟨q, hq, he⟩ := hmem
          simpa only [← he, Homeomorph.symm_apply_apply] using hq
        change h ((h.symm p.val).1, -(h.symm p.val).1) = p.val
        rw [show -(h.symm p.val).1 = (h.symm p.val).2 from by
          simpa only [neg_neg] using congrArg Neg.neg hp]
        exact h.apply_symm_apply p.val
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_fst.comp h.symm.continuous).comp continuous_subtype_val }
  exact
    { hom := TopPair.ofHom (TopCat.ofHom (h : C(N, N))) (TopCat.ofHom (hb : C(_, _)))
        (by ext; rfl)
      inv := TopPair.ofHom (TopCat.ofHom (h.symm : C(N, N)))
        (TopCat.ofHom (hb.symm : C(_, _))) (by
          apply TopCat.ext
          intro p
          change ((h.symm p.val).1, -(h.symm p.val).1) = h.symm p.val
          have hp : h.symm p.val ∈ {p : N | p.1 = -p.2} := by
            have hmem : (p.val : N) ∈ h '' {p : N | p.1 = -p.2} :=
              (nativeTraceSphereEndData_image hR hsmall).symm ▸ p.property
            obtain ⟨q, hq, he⟩ := hmem
            simpa only [← he, Homeomorph.symm_apply_apply] using hq
          exact Prod.ext rfl (by simpa only [neg_neg] using congrArg Neg.neg hp)
        )
      hom_inv_id := by
        apply TopPair.hom_ext_of_fst
        apply TopCat.ext
        intro p
        change h.symm (h p) = p
        exact h.symm_apply_apply p
      inv_hom_id := by
        apply TopPair.hom_ext_of_fst
        apply TopCat.ext
        intro p
        change h (h.symm p) = p
        exact h.apply_symm_apply p }

/-- The actual Hamiltonian composite is homotopic to the ambient identity. -/
def nativeSphereEndHomeomorphHomotopy {R : ℝ} (D : SphereEndShearData R) :
    ContinuousMap.Homotopy (ContinuousMap.id N) (nativeSphereEndHomeomorph D : C(N, N)) where
  toFun p := nativeSphereEndShearFlow D.angularParameter D.scale (-(p.1 : ℝ))
    (nativeSphereEndRotationFlow D (p.1 : ℝ) p.2)
  continuous_toFun := by
    have hr := (contMDiff_edgeHamiltonianFlow (contMDiff_nativeSphereEndRotationHamiltonian D)).continuous
    have hs := (contMDiff_edgeHamiltonianFlow
      (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale)).continuous
    exact hs.comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk
      (hr.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  map_zero_left p := by simp [nativeSphereEndShearFlow, nativeSphereEndRotationFlow]
  map_one_left _ := rfl

/-- Absolute H₂ still generates relative H₂ for the parameterized sphere end. -/
theorem antidiagonalSphere_absolute_surjective :
    Function.Surjective (antidiagonalPair.singularHomologyπ Zₘ 2) := by
  let f := TopPair.singularHomologyMap antidiagonalPairToOffDiagonal Zₘ 2
  let : IsIso f := isIso_singularHomologyMap_antidiagonalPairToOffDiagonal 2
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective f).mp inferInstance
  intro b
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).mp epi_offDiagonalHomologyπ (f b)
  refine ⟨a, hf ?_⟩
  have he := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality antidiagonalPairToOffDiagonal Zₘ 2) a
  simp only [antidiagonalPairToOffDiagonal_fst, TopCat.toSSet.map_id,
    SSet.homologyMap_id, ModuleCat.comp_apply] at he
  exact he.symm.trans ha

end JainFirst.Pairwise.GraphTrace
