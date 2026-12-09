module

public import JainFirst.Unconditional.Polygon.Spec.SelectedSeed
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.Cards.BookkeepingPerturbation

/-!
# Face prescriptions of the selected seed family (node `hamiltonian-relative-extension`, HRE-1)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9i and the proof of
Lemma 9.5: the perturbation datum of arity `d₀` is prescribed near the boundary faces of the
compactified domain space by the data already chosen in the arities `d < d₀` (exact agreement on
the thin parts, smooth extension with the glued values at zero gluing parameters). In the native
interface this is the content of `NativeInterface.SewingCompatible`: on a plumbing patch of parent
arity `n` and component arity `m` the parent datum is compared with the strip data and with the
component datum `D.polygonData m`. Every vertex of a valid domain tree is stable, so the
prescription at arity `n` involves only the pair data and the stable arities below `n`.

* `SameFacePrescription D D' n`: equal pair data and equal data in every arity below `n`.
* `AgreeBelow n a a'`, `ArityOnly n b`: coordinates of the `ℓ¹` seed parameter by arity
  (coordinate `k` has arity `(Nat.unpair k).1`).
* `clm_eq_of_agree`: a continuous linear map on `ℓ¹` that kills the basis vectors outside a set of
  coordinates only reads those coordinates.
* `selectedGeometry_polygonData_eq_of_agreeBelow`: the selected arity-`m` datum depends only on
  the coordinates of arity at most `m`; `selectedGeometry_sameFacePrescription`: parameters that
  agree below arity `n` prescribe the same faces at arity `n`.
* `blockSeedFamilyFloerGeometry_polygonData_congr`: the same statement for arbitrary seed
  families (the whole block-seed class).
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-! ### Face prescriptions -/

section Prescription

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Two geometries prescribe the same faces at arity `n`: the same pair (strip) data and the same
data in every arity below `n` (Seidel §9i: these are the data read on the thin parts and at zero
gluing parameters of every plumbing patch of parent arity `n`). -/
@[expose] def SameFacePrescription (D D' : FloerGeometry (form := form) L) (n : ℕ) : Prop :=
  D.pairData = D'.pairData ∧ ∀ m < n, ∀ (X : Fin (m + 1) → O) (d : PolygonDomain m),
    D.polygonData m X d = D'.polygonData m X d

theorem SameFacePrescription.refl (D : FloerGeometry (form := form) L) (n : ℕ) :
    SameFacePrescription D D n :=
  ⟨rfl, fun _ _ _ _ ↦ rfl⟩

theorem SameFacePrescription.symm {D D' : FloerGeometry (form := form) L} {n : ℕ}
    (h : SameFacePrescription D D' n) : SameFacePrescription D' D n :=
  ⟨h.1.symm, fun m hm X d ↦ (h.2 m hm X d).symm⟩

theorem SameFacePrescription.trans {D D' D'' : FloerGeometry (form := form) L} {n : ℕ}
    (h : SameFacePrescription D D' n) (h' : SameFacePrescription D' D'' n) :
    SameFacePrescription D D'' n :=
  ⟨h.1.trans h'.1, fun m hm X d ↦ (h.2 m hm X d).trans (h'.2 m hm X d)⟩

theorem SameFacePrescription.mono {D D' : FloerGeometry (form := form) L} {n n' : ℕ}
    (h : SameFacePrescription D D' n) (hn : n' ≤ n) : SameFacePrescription D D' n' :=
  ⟨h.1, fun m hm X d ↦ h.2 m (lt_of_lt_of_le hm hn) X d⟩

end Prescription

/-! ### Coordinates of the seed parameter by arity -/

/-- The coordinates of arity below `n` agree (coordinate `k` has arity `(Nat.unpair k).1`). -/
@[expose] def AgreeBelow (n : ℕ) (a a' : Λ) : Prop :=
  ∀ k, (Nat.unpair k).1 < n → a k = a' k

/-- A parameter supported on the coordinates of one arity `n`. -/
@[expose] def ArityOnly (n : ℕ) (b : Λ) : Prop :=
  ∀ k, (Nat.unpair k).1 ≠ n → b k = 0

theorem AgreeBelow.mono {n n' : ℕ} {a a' : Λ} (h : AgreeBelow n a a') (hn : n' ≤ n) :
    AgreeBelow n' a a' :=
  fun k hk ↦ h k (lt_of_lt_of_le hk hn)

/-- An increment supported in arity `n` does not change the coordinates below `n`. -/
theorem agreeBelow_add_of_arityOnly {n : ℕ} (a : Λ) {b : Λ} (hb : ArityOnly n b) :
    AgreeBelow n a (a + b) := by
  intro k hk
  rw [lp.coeFn_add, Pi.add_apply, hb k hk.ne, add_zero]

/-- A continuous linear map on `ℓ¹` that kills every basis vector outside the coordinates `S`
reads only those coordinates. -/
theorem clm_eq_of_agree {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Λ →L[ℝ] F) (S : ℕ → Prop) (hC : ∀ k, ¬ S k → C (lp.single 1 k (1 : ℝ)) = 0)
    {a a' : Λ} (h : ∀ k, S k → a k = a' k) : C a = C a' := by
  have hs := (lp.hasSum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) ENNReal.one_ne_top (a - a')).mapL C
  have hz : (fun k ↦ C (lp.single 1 k ((a - a' : Λ) k))) = fun _ ↦ 0 := by
    funext k
    by_cases hk : S k
    · have h0 : (a - a' : Λ) k = 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, h k hk, sub_self]
      rw [h0, lp.single_zero, map_zero]
    · have hsmul : lp.single 1 k ((a - a' : Λ) k) =
          ((a - a' : Λ) k) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, hC k hk, smul_zero]
  rw [hz] at hs
  have h0 := hs.unique hasSum_zero
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- A continuous linear map on `ℓ¹` that kills every basis vector outside `S` vanishes on a
parameter supported outside `S`'s complement. -/
theorem clm_eq_zero_of_vanish {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : Λ →L[ℝ] F) (S : ℕ → Prop) (hC : ∀ k, ¬ S k → C (lp.single 1 k (1 : ℝ)) = 0)
    {b : Λ} (h : ∀ k, S k → b k = 0) : C b = 0 := by
  rw [clm_eq_of_agree C S hC (a' := 0) (fun k hk ↦ by rw [h k hk]; rfl), map_zero]

/-! ### The selected seed reads only its own arity -/

section Selected

variable (E : Type) [Fintype E]

/-- The selected coefficient of arity `r` kills every basis vector of another arity. -/
theorem selectedSeedCoefficient_single_of_ne (r k : ℕ) (hk : (Nat.unpair k).1 ≠ r) (ζ : ℂ)
    (x : Dart E → UnitSphere) :
    Polygon.selectedSeedCoefficient E r ζ x (lp.single 1 k (1 : ℝ)) = 0 := by
  have h := Polygon.selectedSeedCoefficient_single E r (Nat.unpair k).1 (Nat.unpair k).2 ζ x
  rw [Nat.pair_unpair] at h
  rw [h, ite_eq_right hk]

/-- The selected coefficient of arity `r` reads only the coordinates of arity `r`. -/
theorem selectedSeedCoefficient_eq_of_agree (r : ℕ) (ζ : ℂ) (x : Dart E → UnitSphere)
    {a a' : Λ} (h : ∀ k, (Nat.unpair k).1 = r → a k = a' k) :
    Polygon.selectedSeedCoefficient E r ζ x a = Polygon.selectedSeedCoefficient E r ζ x a' :=
  clm_eq_of_agree _ (fun k ↦ (Nat.unpair k).1 = r)
    (fun k hk ↦ selectedSeedCoefficient_single_of_ne E r k hk ζ x) h

/-- The selected seed of arity `r` reads only the coordinates of arity `r`. -/
theorem selectedSeed_eq_of_agree (r : ℕ) {a a' : Λ}
    (h : ∀ k, (Nat.unpair k).1 = r → a k = a' k) :
    Polygon.selectedSeed E r a = Polygon.selectedSeed E r a' := by
  funext ζ x
  exact selectedSeedCoefficient_eq_of_agree E r ζ x h

/-- The selected seed of arity `r` vanishes on a parameter with no coordinate of arity `r`. -/
theorem selectedSeed_eq_zero_of_vanish (r : ℕ) {b : Λ} (h : ∀ k, (Nat.unpair k).1 = r → b k = 0) :
    Polygon.selectedSeed E r b = fun _ _ ↦ 0 := by
  funext ζ x
  exact clm_eq_zero_of_vanish _ (fun k ↦ (Nat.unpair k).1 = r)
    (fun k hk ↦ selectedSeedCoefficient_single_of_ne E r k hk ζ x) h

end Selected

/-! ### The block-seed class: the arity-`m` datum reads only the seeds of arity at most `m` -/

section Block

/-- The effective seed sum of an arity-`m` domain uses only the seeds of arity at most `m`. -/
theorem blockSeedFamilyHamiltonian_congr {M : Type} {m : ℕ} {η η' : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    (h : ∀ r, r ≤ m → η r = η' r) (d : PolygonDomain m) :
    blockSeedFamilyHamiltonian η d = blockSeedFamilyHamiltonian η' d := by
  funext z x
  unfold blockSeedFamilyHamiltonian
  exact Finset.sum_congr rfl fun r hr ↦ by rw [h r (Finset.mem_Icc.mp hr).2]


variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

theorem withHamiltonian_congr {n : ℕ} {d : PolygonDomain n} (P : PolygonData d form)
    {f f' g g' : ℂ → M → ℝ}
    {sf : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ f p.1 p.2) (d.surface ×ˢ univ)}
    {sg : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ g p.1 p.2) (d.surface ×ˢ univ)}
    {sf' : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ f' p.1 p.2) (d.surface ×ˢ univ)}
    {sg' : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ g' p.1 p.2) (d.surface ×ˢ univ)}
    (hf : f = f') (hg : g = g') :
    P.withHamiltonian f g sf sg = P.withHamiltonian f' g' sf' sg' := by
  subst hf hg
  rfl

/-- **The block-seed datum of arity `m` depends only on the seeds of arity at most `m`.** -/
theorem blockSeedFamilyFloerGeometry_polygonData_congr (D : FloerGeometry (form := form) L)
    {η η' : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    (hη' : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η' r p.1 p.2 v))
    {m : ℕ} (h : ∀ r, r ≤ m → η r = η' r) (X : Fin (m + 1) → O) (d : PolygonDomain m) :
    (blockSeedFamilyFloerGeometry η hη D).polygonData m X d =
      (blockSeedFamilyFloerGeometry η' hη' D).polygonData m X d := by
  by_cases hm : 2 ≤ m
  · have hsum := blockSeedFamilyHamiltonian_congr h d
    simp only [blockSeedFamilyFloerGeometry, ite_eq_left hm]
    unfold blockSeedFamilyPolygonData
    apply withHamiltonian_congr
    · funext z x
      rw [hsum]
    · funext z x
      rw [hsum]
  · have hlt : m < 2 := lt_of_not_ge hm
    rw [blockSeedFamilyFloerGeometry_small η hη D hlt, blockSeedFamilyFloerGeometry_small η' hη' D hlt]

/-- Seed families that agree below arity `n` prescribe the same faces at arity `n`. -/
theorem blockSeedFamilyFloerGeometry_sameFacePrescription (D : FloerGeometry (form := form) L)
    {η η' : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    (hη' : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η' r p.1 p.2 v))
    {n : ℕ} (h : ∀ r, r < n → η r = η' r) :
    SameFacePrescription (blockSeedFamilyFloerGeometry η hη D)
      (blockSeedFamilyFloerGeometry η' hη' D) n :=
  ⟨rfl, fun _ hm X d ↦ blockSeedFamilyFloerGeometry_polygonData_congr D hη hη'
    (fun r hr ↦ h r (lt_of_le_of_lt hr hm)) X d⟩

end Block

/-! ### The selected family -/

section SelectedFamily

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **HRE-1(b).** The selected arity-`m` datum depends only on the seed coordinates of arity at
most `m`. -/
theorem selectedGeometry_polygonData_eq_of_agreeBelow {m : ℕ} {a a' : Λ}
    (h : AgreeBelow (m + 1) a a') (X : Fin (m + 1) → Option V2.Label) (d : PolygonDomain m) :
    (Polygon.selectedGeometry G φ a).polygonData m X d =
      (Polygon.selectedGeometry G φ a').polygonData m X d := by
  unfold Polygon.selectedGeometry blockSeedParameterGeometry
  apply blockSeedFamilyFloerGeometry_polygonData_congr
  intro r hr
  exact selectedSeed_eq_of_agree E r fun k hk ↦ h k (by omega)

/-- **HRE-1(b).** Seed parameters that agree below arity `n` prescribe the same faces at arity
`n` (same pair data, same data in every lower arity). -/
theorem selectedGeometry_sameFacePrescription {n : ℕ} {a a' : Λ} (h : AgreeBelow n a a') :
    SameFacePrescription (Polygon.selectedGeometry G φ a) (Polygon.selectedGeometry G φ a') n := by
  refine ⟨?_, fun m hm X d ↦ selectedGeometry_polygonData_eq_of_agreeBelow G φ
    (h.mono (by omega)) X d⟩
  simp only [Polygon.selectedGeometry_pairData]

end SelectedFamily

end JainFirst.Unconditional.Perturbation
