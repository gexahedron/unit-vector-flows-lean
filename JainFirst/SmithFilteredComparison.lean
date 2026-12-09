module

public import TauCeti.Algebra.Homology.SquareZero.Quotient
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The complete filtered comparison used in Smith's Theorem C

Smith, arXiv:2308.03438v4, Theorem 4.5 and Proposition 4.6 use a quasi-isomorphism on
every associated graded piece, not merely an injection on graded cohomology. We prove the
E₁ comparison by successive approximation in the mapping cone, using Tau Ceti's complete
filtration and square-zero homology APIs. A differential module may be the total module of
a parity complex; no boundedness in cohomological degree is imposed here.

The filtrations start at the whole module (exhaustiveness), are decreasing, complete and
separated, and are preserved by both differentials and the comparison map. No Noetherian,
flatness, characteristic or reducedness hypothesis is used by the comparison itself.
Noetherianity and flatness enter when constructing the completed geometric complexes.
-/

@[expose] public noncomputable section

namespace JainFirst.SmithComparison

open LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The `n`th associated graded module, with the next level traced to the current level. -/
abbrev GradedPiece (F : ℕ → Submodule R M) (n : ℕ) :=
  F n ⧸ (F (n + 1)).comap (F n).subtype

/-- The associated graded map of a filtration-preserving linear map. -/
def gradedMap (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (f : M →ₗ[R] N)
    (hf : ∀ n, F n ≤ (G n).comap f) (n : ℕ) :
    GradedPiece F n →ₗ[R] GradedPiece G n :=
  ((F (n + 1)).comap (F n).subtype).mapQ ((G (n + 1)).comap (G n).subtype)
    (f.restrict (hf n)) (fun _ hx ↦ hf (n + 1) hx)

/-- On representatives, the graded map is induced by the original map. -/
@[simp] theorem gradedMap_mk (F : ℕ → Submodule R M) (G : ℕ → Submodule R N)
    (f : M →ₗ[R] N) (hf : ∀ n, F n ≤ (G n).comap f) (n : ℕ) (x : F n) :
    gradedMap F G f hf n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f x, hf n x.property⟩ : G n) := rfl

/-- Associated graded differentials square to zero. -/
theorem gradedMap_square (F : ℕ → Submodule R M) (d : Module.End R M)
    (hd : d ∘ₗ d = 0) (hdf : ∀ n, F n ≤ (F n).comap d) (n : ℕ) :
    gradedMap F F d hdf n ∘ₗ gradedMap F F d hdf n = 0 := by
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, gradedMap_mk,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  change d (d x.val) ∈ F (n + 1)
  have hx : d (d x.val) = 0 := LinearMap.congr_fun hd x.val
  rw [hx]
  exact zero_mem _

/-- A filtered chain map induces a chain map on each associated graded piece. -/
theorem gradedMap_comm (F : ℕ → Submodule R M) (G : ℕ → Submodule R N)
    (d : Module.End R M) (e : Module.End R N) (f : M →ₗ[R] N)
    (hf : f ∘ₗ d = e ∘ₗ f) (hdf : ∀ n, F n ≤ (F n).comap d)
    (hef : ∀ n, G n ≤ (G n).comap e) (hff : ∀ n, F n ≤ (G n).comap f) (n : ℕ) :
    gradedMap F G f hff n ∘ₗ gradedMap F F d hdf n =
      gradedMap G G e hef n ∘ₗ gradedMap F G f hff n := by
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, gradedMap_mk]
  congr 1
  exact Subtype.ext (LinearMap.congr_fun hf x.val)

/-- Finite products preserve completeness and separatedness of filtrations. -/
theorem completeFiltration_prod {F : ℕ → Submodule R M} {G : ℕ → Submodule R N}
    (hF : TauCeti.IsCompleteFiltration F) (hG : TauCeti.IsCompleteFiltration G) :
    TauCeti.IsCompleteFiltration (fun n ↦ (F n).prod (G n)) where
  antitone _ _ h := Submodule.prod_mono (hF.antitone h) (hG.antitone h)
  eq_zero_of_forall_mem x hx := Prod.ext
    (hF.eq_zero_of_forall_mem x.1 fun n ↦ (hx n).1)
    (hG.eq_zero_of_forall_mem x.2 fun n ↦ (hx n).2)
  exists_limit x hx := by
    obtain ⟨a, ha⟩ := hF.exists_limit (fun n ↦ (x n).1) fun n ↦ (hx n).1
    obtain ⟨b, hb⟩ := hG.exists_limit (fun n ↦ (x n).2) fun n ↦ (hx n).2
    exact ⟨(a, b), fun n ↦ ⟨ha n, hb n⟩⟩

private theorem cone_correction
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R N)
    (d : Module.End R M) (e : Module.End R N) (f : M →ₗ[R] N)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hdf : ∀ n, F n ≤ (F n).comap d) (hef : ∀ n, G n ≤ (G n).comap e)
    (hff : ∀ n, F n ≤ (G n).comap f)
    (hgr : ∀ n, Function.Bijective (homologyMap (gradedMap F G f hff n)
      (gradedMap_square F d hd hdf n) (gradedMap_square G e he hef n)
      (gradedMap_comm F G d e f hf hdf hef hff n)))
    (n : ℕ) (z : M × N) (hz : z ∈ (F n).prod (G n))
    (hcycle : mappingCone d e f z = 0) :
    ∃ w ∈ (F n).prod (G n), z - mappingCone d e f w ∈
      (F (n + 1)).prod (G (n + 1)) := by
  let x : F n := ⟨z.1, hz.1⟩
  let y : G n := ⟨z.2, hz.2⟩
  rw [mappingCone_apply, Prod.mk_eq_zero] at hcycle
  have hz₁ : d z.1 = 0 := neg_eq_zero.mp hcycle.1
  have hz₂ : f z.1 + e z.2 = 0 := hcycle.2
  have hc : (Submodule.Quotient.mk x, Submodule.Quotient.mk y) ∈
      ker (mappingCone (gradedMap F F d hdf n) (gradedMap G G e hef n)
        (gradedMap F G f hff n)) := by
    rw [mem_ker, mappingCone_apply, Prod.mk_eq_zero]
    constructor
    · rw [neg_eq_zero, gradedMap_mk, Submodule.Quotient.mk_eq_zero]
      change d z.1 ∈ F (n + 1)
      rw [hz₁]
      exact zero_mem _
    · rw [gradedMap_mk, gradedMap_mk, ← Submodule.Quotient.mk_add,
        Submodule.Quotient.mk_eq_zero]
      change f z.1 + e z.2 ∈ G (n + 1)
      rw [hz₂]
      exact zero_mem _
  obtain ⟨⟨a, b⟩, hab⟩ := (ker_le_range_mappingCone_iff _
    (gradedMap_square F d hd hdf n) (gradedMap_square G e he hef n)
    (gradedMap_comm F G d e f hf hdf hef hff n)).mpr (hgr n) hc
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine ⟨(a.val, b.val), ⟨a.property, b.property⟩, ?_, ?_⟩
  · have ha := congrArg Prod.fst hab
    simp only [mappingCone_apply, gradedMap_mk, ← Submodule.Quotient.mk_neg] at ha
    rw [Submodule.Quotient.eq] at ha
    change z.1 - (mappingCone d e f (a.val, b.val)).1 ∈ F (n + 1)
    rw [mappingCone_apply]
    exact sub_mem_comm_iff.mp ha
  · have hb := congrArg Prod.snd hab
    simp only [mappingCone_apply, gradedMap_mk, ← Submodule.Quotient.mk_add] at hb
    rw [Submodule.Quotient.eq] at hb
    change z.2 - (mappingCone d e f (a.val, b.val)).2 ∈ G (n + 1)
    rw [mappingCone_apply]
    exact sub_mem_comm_iff.mp hb

/-- **Complete filtered E₁ comparison.** A filtered chain map is a quasi-isomorphism if
both filtrations are complete and separated, start at the whole module, and every associated
graded map is a quasi-isomorphism. This includes total modules of parity complexes and
does not require a first-quadrant or finite-length condition. -/
theorem homologyMap_bijective_of_complete
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R N)
    (hF : TauCeti.IsCompleteFiltration F) (hG : TauCeti.IsCompleteFiltration G)
    (hF0 : F 0 = ⊤) (hG0 : G 0 = ⊤)
    (d : Module.End R M) (e : Module.End R N) (f : M →ₗ[R] N)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hdf : ∀ n, F n ≤ (F n).comap d) (hef : ∀ n, G n ≤ (G n).comap e)
    (hff : ∀ n, F n ≤ (G n).comap f)
    (hgr : ∀ n, Function.Bijective (homologyMap (gradedMap F G f hff n)
      (gradedMap_square F d hd hdf n) (gradedMap_square G e he hef n)
      (gradedMap_comm F G d e f hf hdf hef hff n))) :
    Function.Bijective (homologyMap f hd he hf) := by
  apply (ker_le_range_mappingCone_iff f hd he hf).mp
  let D := mappingCone d e f
  let H (n : ℕ) := (F n).prod (G n)
  have hD : D ∘ₗ D = 0 := mappingCone_comp_self f hd he hf
  let Z := ker D
  let δ : M × N →ₗ[R] Z := D.codRestrict Z fun x ↦ LinearMap.congr_fun hD x
  let HZ (n : ℕ) := (H n).comap Z.subtype
  have hH : TauCeti.IsCompleteFiltration H := completeFiltration_prod hF hG
  have hsurj := hH.surjOn (G := HZ)
    (fun z hz ↦ Subtype.ext (hH.eq_zero_of_forall_mem z.val hz)) δ
    (fun n ↦ by
      rintro _ ⟨x, hx, rfl⟩
      change mappingCone d e f x ∈ (F n).prod (G n)
      rw [mappingCone_apply]
      exact ⟨(F n).neg_mem (hdf n hx.1),
        Submodule.add_mem _ (hff n hx.1) (hef n hx.2)⟩)
    (fun n z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := cone_correction F G d e f hd he hf hdf hef hff hgr
        n z.val hz z.property
      exact ⟨w, hw, hzw⟩)
  intro z hz
  obtain ⟨w, _, hw⟩ := hsurj (show (⟨z, hz⟩ : Z) ∈ HZ 0 from by
    change z ∈ (F 0).prod (G 0)
    simp [hF0, hG0])
  exact ⟨w, congrArg Subtype.val hw⟩

section Adic

variable {A : Type*} [CommRing A] {P Q : Type*}
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]

/-- The ideal-power filtration of a module. -/
abbrev adicFiltration (I : Ideal A) (P : Type*) [AddCommGroup P] [Module A P]
    (n : ℕ) : Submodule A P := I ^ n • ⊤

/-- Mathlib's adic completeness supplies the complete separated filtration used above. -/
theorem completeFiltration_adic (I : Ideal A) [IsAdicComplete I P] :
    TauCeti.IsCompleteFiltration (adicFiltration I P) where
  antitone _ _ h := Submodule.pow_smul_top_le I P h
  eq_zero_of_forall_mem x hx := IsHausdorff.haus (I := I) inferInstance x fun n ↦ by
    rw [SModEq.zero]
    exact hx n
  exists_limit x hx := by
    have hdiff {m n : ℕ} (hmn : m ≤ n) : x n - x m ∈ adicFiltration I P m := by
      induction n, hmn using Nat.le_induction with
      | base => simpa only [sub_self] using (adicFiltration I P m).zero_mem
      | succ n hmn ih =>
        rw [← sub_add_sub_cancel (x (n + 1)) (x n) (x m)]
        exact (adicFiltration I P m).add_mem
          (Submodule.pow_smul_top_le I P hmn (hx n)) ih
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := x) fun hmn ↦ by
      rw [SModEq.sub_mem]
      exact sub_mem_comm_iff.mp (hdiff hmn)
    refine ⟨L, fun n ↦ ?_⟩
    exact SModEq.sub_mem.mp (hL n).symm

/-- Conversely, the complete separated ideal-power filtration gives Mathlib's adic
completeness. This lets the infinite-product result supply adic typeclass inputs. -/
theorem adicComplete_of_completeFiltration (I : Ideal A)
    (h : TauCeti.IsCompleteFiltration (adicFiltration I P)) : IsAdicComplete I P where
  haus' x hx := h.eq_zero_of_forall_mem x fun n ↦ SModEq.zero.mp (hx n)
  prec' x hx := by
    obtain ⟨L, hL⟩ := h.exists_limit x fun n ↦
      SModEq.sub_mem.mp (hx (Nat.le_succ n)).symm
    exact ⟨L, fun n ↦ SModEq.sub_mem.mpr (sub_mem_comm_iff.mp (hL n))⟩

/-- Every linear map preserves ideal powers; this is the required continuity condition. -/
theorem preserves_adicFiltration (I : Ideal A) (f : P →ₗ[A] Q) (n : ℕ) :
    adicFiltration I P n ≤ (adicFiltration I Q n).comap f := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- **Adic E₁ comparison.** Adically complete differential modules need only the
quasi-isomorphisms on their actual associated graded pieces as additional input. -/
theorem homologyMap_bijective_of_adic (I : Ideal A) [IsAdicComplete I P]
    [IsAdicComplete I Q] (d : Module.End A P) (e : Module.End A Q) (f : P →ₗ[A] Q)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hgr : ∀ n, Function.Bijective
      (homologyMap
        (gradedMap (adicFiltration I P) (adicFiltration I Q) f (preserves_adicFiltration I f) n)
        (gradedMap_square _ d hd (preserves_adicFiltration I d) n)
        (gradedMap_square _ e he (preserves_adicFiltration I e) n)
        (gradedMap_comm _ _ d e f hf (preserves_adicFiltration I d)
          (preserves_adicFiltration I e) (preserves_adicFiltration I f) n))) :
    Function.Bijective (homologyMap f hd he hf) :=
  homologyMap_bijective_of_complete _ _ (completeFiltration_adic I)
    (completeFiltration_adic I) (by simp [adicFiltration]) (by simp [adicFiltration])
    d e f hd he hf (preserves_adicFiltration I d) (preserves_adicFiltration I e)
    (preserves_adicFiltration I f) hgr

end Adic

end JainFirst.SmithComparison
