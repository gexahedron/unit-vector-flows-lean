module

public import JainFirst.HamiltonianBubbleTransport
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.HamiltonianBubbleTransport
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all TauCeti.Topology.Category.TopPair
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! A prescribed target transplant acts on the actual integral class and the
actual compact-open marked conformal quotient, without changing the source. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {L : Set M} {S : Set N}

variable (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : ∀ x, x ∈ L ↔ φ x ∈ S)

local notation "P" => TopPair.ofSubsetIso φ.toHomeomorph hφ
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The full integral class of the prescribed physical image. -/
def roundDiscHamiltonianTransportClass (β : DiscClass L) : DiscClass S :=
  TopPair.singularHomologyMap (P).hom Zₘ 2 β

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
private theorem target_class (u : Disc I L) :
    (u.mapDiffeomorph φ (fun x ↦ (hφ x).1)).relClass =
      roundDiscHamiltonianTransportClass φ hφ u.relClass := by
  have h : (u.mapDiffeomorph φ (fun x ↦ (hφ x).1)).pairMap = u.pairMap ≫ (P).hom :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, h, TopPair.singularHomologyMap_comp]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem roundDisc_ham_inverseMem (hbrane : ∀ x : M, x ∈ L ↔ φ x ∈ S) (y : N) : y ∈ S ↔ φ.symm y ∈ L := by
  have h := (hbrane (φ.symm y)).symm
  rwa [φ.apply_symm_apply] at h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem roundDisc_ham_inverseClass (β : DiscClass L) :
    roundDiscHamiltonianTransportClass φ.symm (roundDisc_ham_inverseMem φ hφ)
      (roundDiscHamiltonianTransportClass φ hφ β) = β := by
  let T : (TopPair.ofSubset (X := TopCat.of M) L) ≅ (TopPair.ofSubset (X := TopCat.of N) S) :=
    TopPair.ofSubsetIso φ.toHomeomorph hφ
  let T' : (TopPair.ofSubset (X := TopCat.of N) S) ≅ (TopPair.ofSubset (X := TopCat.of M) L) :=
    TopPair.ofSubsetIso φ.symm.toHomeomorph (roundDisc_ham_inverseMem φ hφ)
  have he : T'.hom = T.inv := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ ?_)
    change φ.symm y = φ.symm y
    rfl
  change TopPair.singularHomologyMap T'.hom Zₘ 2 (TopPair.singularHomologyMap T.hom Zₘ 2 β) = β
  rw [he, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
    T.hom_inv_id, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]

variable {A : SmoothAlmostComplexStructure I M} {B : SmoothAlmostComplexStructure I' N}
  {k : ℕ} {β : DiscClass L} {γ : DiscClass S}

/-- Preserve every ordered mark and postcompose the actual closed disc. -/
def roundDiscHamiltonianTransportMarked (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) (u : MarkedDisc A k β) :
    MarkedDisc B k γ where
  map := ⟨u.map.val.mapDiffeomorph φ (fun x ↦ (hφ x).1),
    Disc.isHolomorphic_mapDiffeomorph φ _ (hA ▸ u.map.property)⟩
  class_eq := by rw [target_class φ hφ, u.class_eq, hβ]
  mark := u.mark

theorem roundDiscHamiltonianTransportMarked_continuous (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) :
    Continuous (roundDiscHamiltonianTransportMarked (k := k) φ hφ hA hβ) := by
  have hc : Continuous (fun u : MarkedDisc A k β ↦ (u.map.val.closedMap, u.mark.toFun)) :=
    continuous_induced_dom
  apply continuous_induced_rng.2
  exact ((ContinuousMap.continuous_postcomp (⟨φ, φ.continuous⟩ : C(M, N))).comp hc.fst).prodMk hc.snd

def roundDiscHamiltonianTransportQuotientMap (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) : DiscModuli A k β → DiscModuli B k γ :=
  Quotient.map' (roundDiscHamiltonianTransportMarked φ hφ hA hβ) (by
    rintro u v ⟨f, h, hm⟩
    exact ⟨f, fun z hz ↦ congrArg φ (h hz), hm⟩)

private theorem real_quotient_topology {V T X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace T] {C : ModelWithCorners ℝ V T} [MetricSpace X] [ChartedSpace T X]
    [IsManifold C ∞ X] {D : Set X} (J : SmoothAlmostComplexStructure C X) (n : ℕ) (α : DiscClass D) :
    discModuliTopology J n α = inferInstanceAs (TopologicalSpace (Quotient (MarkedDisc.reparametrization J n α))) := by
  rfl

/-- The descended map is continuous for the original compact-open quotients. -/
theorem roundDiscHamiltonianTransportQuotientMap_continuous
    (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) :
    Continuous (roundDiscHamiltonianTransportQuotientMap (k := k) φ hφ hA hβ) := by
  rw [show (discModuliTopology A k β) = _ from real_quotient_topology A k β,
    show (discModuliTopology B k γ) = _ from real_quotient_topology B k γ]
  unfold roundDiscHamiltonianTransportQuotientMap
  apply Continuous.quotient_map'
  exact roundDiscHamiltonianTransportMarked_continuous φ hφ hA hβ

/-- Honest compact-open quotient transport along the prescribed diffeomorphism.
Neither the conformal equivalence relation nor any marked point is replaced. -/
def roundDiscHamiltonianTransportMarkedHomeomorph
    (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) : DiscModuli A k β ≃ₜ DiscModuli B k γ := by
  have hB : B = SmoothAlmostComplexStructure.pullback φ.symm A := by
    rw [hA, ← SmoothAlmostComplexStructure.pullback_trans, Diffeomorph.symm_trans_self,
      SmoothAlmostComplexStructure.pullback_refl]
  let hmem : ∀ y : N, y ∈ S ↔ φ.symm y ∈ L := roundDisc_ham_inverseMem φ hφ
  have hγ : roundDiscHamiltonianTransportClass φ.symm hmem γ = β := by
    rw [← hβ]
    exact roundDisc_ham_inverseClass φ hφ β
  refine { toFun := roundDiscHamiltonianTransportQuotientMap φ hφ hA hβ
           invFun := roundDiscHamiltonianTransportQuotientMap φ.symm hmem hB hγ
           left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro x
    induction x using Quotient.inductionOn with
    | h u =>
      exact Quotient.sound (s := MarkedDisc.reparametrization A k β)
        ⟨DiscAutomorphism.refl, fun z _ ↦ φ.symm_apply_apply (u.map.val z), fun _ ↦ rfl⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h u =>
      exact Quotient.sound (s := MarkedDisc.reparametrization B k γ)
        ⟨DiscAutomorphism.refl, fun z _ ↦ φ.apply_symm_apply (u.map.val z), fun _ ↦ rfl⟩
  · exact roundDiscHamiltonianTransportQuotientMap_continuous φ hφ hA hβ
  · exact roundDiscHamiltonianTransportQuotientMap_continuous φ.symm hmem hB hγ

@[simp] theorem roundDiscHamiltonianTransportMarkedHomeomorph_mk
    (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) (u : MarkedDisc A k β) :
    roundDiscHamiltonianTransportMarkedHomeomorph φ hφ hA hβ (Quotient.mk _ u) =
      Quotient.mk _ (roundDiscHamiltonianTransportMarked φ hφ hA hβ u) := rfl

/-- The literal brane evaluation is carried to the actual image brane. -/
theorem roundDiscHamiltonianTransportMarkedHomeomorph_eval
    (hA : A = SmoothAlmostComplexStructure.pullback φ B)
    (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ) (j : Fin k) (x : DiscModuli A k β) :
    (DiscModuli.eval j (roundDiscHamiltonianTransportMarkedHomeomorph φ hφ hA hβ x)).val =
      φ (DiscModuli.eval j x).val := by
  induction x using Quotient.inductionOn
  rw [roundDiscHamiltonianTransportMarkedHomeomorph_mk]
  rfl

end JainFirst.NativeInterface.V2
