module

public import JainFirst.Unconditional.CollarValueUniqueness.TrineSupport

/-!
# Value uniqueness (absorption) for the coherent local-S correction family

Lane `collar_value_uniqueness`, agent T: the absorption step of blueprint action `collar-coverage`, for the
retained coherent local-S family `C : TrineCoherentCorrectionFamily A hδ Csl`
(`JainFirst/Unconditional/TrineCoherentCorrections/Interfaces.lean`).

For every member `b` of the complete finite carrier and every neck `ℓ` past a later threshold `N ≥ C.neck`,
every zero `y` of the family's literal original offset equation
`offsetSection (A.branches b).inverse (originalPacket A b ℓ _) (originalOffset A b ℓ _)` that lies in the
original tube region `(originalPacket A b ℓ _).tube.region`, in the range of the family's OWN right inverse
`C.right_inverse b ℓ _` (equivalently in the retained two-phase slice) and whose continuous coordinate values
satisfy `‖(originalPacket A b ℓ _).tube.fullBoundedValue y‖ ≤ ν₀` satisfies the a priori bound
`‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ _‖` and IS the family's correction `C.correction b ℓ _`.

No new correction family, inverse, frame, weight or datum is selected; only the neck threshold increases. The
tolerance is `ν₀ = 1 / (4 * C.bound * (K + 1))` with `K` the fibre Lipschitz constant
`(A.branches b).inverse.whole_data.bound` of the member's original coefficient data (for common constants, a
maximum over the finite carrier). The neck threshold makes the original defect
`2 * C.bound * ‖originalOffset A b ℓ _‖` at most the family's uniqueness radius `C.radius`.

The family record does not contain the sign of `rate`, and nothing in it forces the original offsets to
decay when `rate ≤ 0`. Each general statement is therefore given in two forms:

* rate form (`hrate : 0 < rate`, the hypothesis of the existence theorems
  `exists_trineCoherentCorrectionFamily*`): the defect is controlled by `norm_originalOffset_le`;
* height form (the height Hamiltonian `hH` and round ends `hRound` of the datum, the hypotheses of
  `exists_trineCoherentCorrectionFamily_of_originalPackets` besides `hrate`): the defect is controlled by the
  published uniform offset decay `exists_trineHeight_family_uniform_nonlinearTube_offsets`, with no condition
  on `rate`.

At the selected datum (`OriginalLocalPacket`) both `hH` and `hRound` are fields of the height family and the
carrier is finite (`finite_brokenConfigurations_of_originalLocalPacket`), so those corollaries have NO
hypothesis beyond the family.

Main statements:

* T-T1 `exists_valueUniqueness` (rate form), `exists_valueUniqueness_of_height` (height form);
* T-T2 `exists_sliceValueUniqueness`, `exists_sliceValueUniqueness_of_height` (membership in the two-phase
  slice in place of the range);
* T-T3 `exists_valueUniqueness_uniform`, `exists_sliceValueUniqueness_uniform` (rate form),
  `exists_valueUniqueness_uniform_of_height`, `exists_sliceValueUniqueness_uniform_of_height` (height form),
  under `[Finite (TrineHeightBrokenConfigurations D)]`: ONE `ν₀` and ONE `N` for all members;
  `exists_valueUniqueness_uniform_of_originalLocalPacket`,
  `exists_sliceValueUniqueness_uniform_of_originalLocalPacket` at the selected datum;
* consumer fit (`huniq` of `JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness`):
  `exists_stripCover_uniqueness`, `exists_stripCover_uniqueness_of_originalLocalPacket`. The family's tube,
  section, inverse and correction exist only at necks `ℓ ≥ C.neck` (proof-dependent packets), so the literal
  `∀ R : ℝ` families of that consumer are quantified: for ANY total families that agree with the retained
  ones past the threshold, the hypothesis `huniq` holds verbatim with `R₀ = N`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.Trine

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Y" => StripLp (E := TrineArcFibre) 4
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

/-! ## The tolerance -/

/-- The value tolerance for an inverse bound `C.bound` and a Lipschitz bound `K`. -/
abbrev tolerance (C : TrineCoherentCorrectionFamily A hδ Csl) (K : ℝ) : ℝ :=
  1 / (4 * C.bound * (K + 1))

theorem tolerance_pos (C : TrineCoherentCorrectionFamily A hδ Csl) {K : ℝ} (hK : 0 ≤ K) :
    0 < tolerance C K :=
  one_div_pos.mpr (mul_pos (mul_pos (by norm_num) C.bound_pos) (by linarith))

/-- Values below the tolerance of `K' ≥ K` satisfy the smallness `4 * C.bound * K * ‖values‖ ≤ 1`. -/
theorem mul_le_one_of_le_tolerance (C : TrineCoherentCorrectionFamily A hδ Csl) {K K' v : ℝ}
    (hK : 0 ≤ K) (hKK' : K ≤ K') (hv0 : 0 ≤ v) (hv : v ≤ tolerance C K') :
    4 * C.bound * K * v ≤ 1 := by
  have hc : 0 < 4 * C.bound * (K' + 1) :=
    mul_pos (mul_pos (by norm_num) C.bound_pos) (by linarith)
  have hcv : 4 * C.bound * (K' + 1) * tolerance C K' = 1 := mul_one_div_cancel hc.ne'
  have hA : 0 ≤ 4 * C.bound := mul_nonneg (by norm_num) C.bound_pos.le
  calc 4 * C.bound * K * v ≤ 4 * C.bound * (K' + 1) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) hv0
    _ ≤ 4 * C.bound * (K' + 1) * tolerance C K' := mul_le_mul_of_nonneg_left hv hc.le
    _ = 1 := hcv

/-! ## From the defect bound to value uniqueness (intermediate) -/

/-- **One member, past a neck where the defect bound holds, with Lipschitz bound `K`.** -/
theorem valueUnique_of_neck (C : TrineCoherentCorrectionFamily A hδ Csl)
    (b : TrineHeightBrokenConfigurations D) {N K : ℝ} (hK : lipschitzConstant A b ≤ K)
    (hN : ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) (hNℓ : N ≤ ℓ) (y : Source (A.branches b).inverse ℓ)
    (hy : y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region)
    (hyQ : y ∈ (C.right_inverse b ℓ h).range)
    (hyz : offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
      (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0)
    (hyv : ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤
      tolerance C K) :
    ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
      y = C.correction b ℓ h :=
  valueUnique_of_defect C b ℓ h (hN ℓ h hNℓ) y hy hyQ hyz
    (mul_le_one_of_le_tolerance C (lipschitzConstant_nonneg A b) hK (norm_nonneg _) hyv)

/-- The defect bound past one neck, from `0 < rate`, uniform in the member. -/
theorem exists_neck_of_rate (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate) :
    ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ),
      N ≤ ℓ → 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_defect_le_of_rate C hrate)
  exact ⟨N, (hN N le_rfl).1, fun b ℓ h hNℓ ↦ (hN ℓ hNℓ).2 b h⟩

/-- The defect bound past one neck for one member, from the height datum. -/
theorem exists_neck_of_height (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ N : ℝ, C.neck ≤ N ∧ ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ),
      N ≤ ℓ → 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_defect_le_of_height C ε hε hπ hH hRound b)
  exact ⟨N, (hN N le_rfl).1, fun ℓ h hNℓ ↦ (hN ℓ hNℓ).2 h⟩

/-- The defect bound past one neck for all members of a finite carrier, from the height datum. -/
theorem exists_neck_of_height_uniform [Finite (TrineHeightBrokenConfigurations D)]
    (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w) :
    ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ),
      N ≤ ℓ → 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius := by
  have hEv : ∀ᶠ ℓ : ℝ in atTop, C.neck ≤ ℓ ∧ ∀ (b : TrineHeightBrokenConfigurations D)
      (h : C.neck ≤ ℓ),
      2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤ C.radius :=
    (eventually_ge_atTop C.neck).and (eventually_all.2 fun b ↦
      (eventually_defect_le_of_height C ε hε hπ hH hRound b).mono fun _ h ↦ h.2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEv
  exact ⟨N, (hN N le_rfl).1, fun b ℓ h hNℓ ↦ (hN ℓ hNℓ).2 b h⟩

/-- One Lipschitz bound for all members of a finite carrier. -/
theorem exists_lipschitzConstant_le [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : TrineHeightBrokenConfigurations D, lipschitzConstant A b ≤ K := by
  classical
  let := Fintype.ofFinite (TrineHeightBrokenConfigurations D)
  let bounds : Finset ℝ := insert 0 (Finset.univ.image (lipschitzConstant A))
  have hne : bounds.Nonempty := Finset.insert_nonempty _ _
  refine ⟨bounds.max' hne, Finset.le_max' bounds 0 (Finset.mem_insert_self _ _), fun b ↦ ?_⟩
  exact Finset.le_max' bounds _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ b)))

/-! ## T-T1: one member (range of the family's own right inverse) -/

/-- **T-T1, rate form.** -/
theorem exists_valueUniqueness (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_neck_of_rate C hrate).elim fun N hN ↦
    ⟨tolerance C (lipschitzConstant A b), tolerance_pos C (lipschitzConstant_nonneg A b), N, hN.1,
      fun ℓ h hNℓ y hy hyQ hyz hyv ↦
        valueUnique_of_neck C b le_rfl (hN.2 b) ℓ h hNℓ y hy hyQ hyz hyv⟩

/-- **T-T1, height form** (no condition on `rate`). -/
theorem exists_valueUniqueness_of_height (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_neck_of_height C ε hε hπ hH hRound b).elim fun N hN ↦
    ⟨tolerance C (lipschitzConstant A b), tolerance_pos C (lipschitzConstant_nonneg A b), N, hN.1,
      fun ℓ h hNℓ y hy hyQ hyz hyv ↦
        valueUnique_of_neck C b le_rfl hN.2 ℓ h hNℓ y hy hyQ hyz hyv⟩

/-! ## T-T2: one member (the retained two-phase slice) -/

/-- **T-T2, rate form.** -/
theorem exists_sliceValueUniqueness (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_valueUniqueness C hrate b).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun ℓ h hNℓ y hy hyS hyz hyv ↦
      hN.2 ℓ h hNℓ y hy ((C.inverse_range b ℓ h).ge hyS) hyz hyv⟩

/-- **T-T2, height form** (no condition on `rate`). -/
theorem exists_sliceValueUniqueness_of_height (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_valueUniqueness_of_height C ε hε hπ hH hRound b).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun ℓ h hNℓ y hy hyS hyz hyv ↦
      hN.2 ℓ h hNℓ y hy ((C.inverse_range b ℓ h).ge hyS) hyz hyv⟩

/-! ## T-T3: one tolerance and one neck for the whole finite carrier -/

/-- **T-T3, rate form (range).** -/
theorem exists_valueUniqueness_uniform [Finite (TrineHeightBrokenConfigurations D)]
    (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
      (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_lipschitzConstant_le A).elim fun K hK ↦ (exists_neck_of_rate C hrate).elim fun N hN ↦
    ⟨tolerance C K, tolerance_pos C hK.1, N, hN.1, fun b ℓ h hNℓ y hy hyQ hyz hyv ↦
      valueUnique_of_neck C b (hK.2 b) (hN.2 b) ℓ h hNℓ y hy hyQ hyz hyv⟩

/-- **T-T3, rate form (two-phase slice).** -/
theorem exists_sliceValueUniqueness_uniform [Finite (TrineHeightBrokenConfigurations D)]
    (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
      (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_valueUniqueness_uniform C hrate).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun b ℓ h hNℓ y hy hyS hyz hyv ↦
      hN.2 b ℓ h hNℓ y hy ((C.inverse_range b ℓ h).ge hyS) hyz hyv⟩

/-- **T-T3, height form (range)** (no condition on `rate`). -/
theorem exists_valueUniqueness_uniform_of_height [Finite (TrineHeightBrokenConfigurations D)]
    (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
      (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_lipschitzConstant_le A).elim fun K hK ↦
    (exists_neck_of_height_uniform C ε hε hπ hH hRound).elim fun N hN ↦
      ⟨tolerance C K, tolerance_pos C hK.1, N, hN.1, fun b ℓ h hNℓ y hy hyQ hyz hyv ↦
        valueUnique_of_neck C b (hK.2 b) (hN.2 b) ℓ h hNℓ y hy hyQ hyz hyv⟩

/-- **T-T3, height form (two-phase slice)** (no condition on `rate`). -/
theorem exists_sliceValueUniqueness_uniform_of_height [Finite (TrineHeightBrokenConfigurations D)]
    (C : TrineCoherentCorrectionFamily A hδ Csl)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
      (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h :=
  (exists_valueUniqueness_uniform_of_height C ε hε hπ hH hRound).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun b ℓ h hNℓ y hy hyS hyz hyv ↦
      hN.2 b ℓ h hNℓ y hy ((C.inverse_range b ℓ h).ge hyS) hyz hyv⟩

/-! ## T-T3 at the selected datum: no hypothesis beyond the family -/

/-- **T-T3 at the selected datum (range).** For the original local packet of the selected height datum
(`originalLocalPacket_selector`), every coherent local-S family has one tolerance and one neck for the whole
finite carrier. No hypothesis on `rate`, the height datum or finiteness: all are derived. -/
theorem exists_valueUniqueness_uniform_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations (F.data a))
      (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h := by
  have := finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact exists_valueUniqueness_uniform_of_height C ε hε hπ (F.height a) (F.roundEnds a)

/-- **T-T3 at the selected datum (two-phase slice).** -/
theorem exists_sliceValueUniqueness_uniform_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ (b : TrineHeightBrokenConfigurations (F.data a))
      (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h := by
  have := finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact exists_sliceValueUniqueness_uniform_of_height C ε hε hπ (F.height a) (F.roundEnds a)

/-! ## Consumer fit: the hypothesis `huniq` of `stripCover_of_sliceCloseness` -/

/-- The moving trace planes of member `b`: the planes of its original weighted source at every neck. -/
abbrev memberPlanes (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) : ℝ → Bool → ℝ → Submodule ℝ TrineArcFibre :=
  fun ℓ ↦ chordSplicedPlanes D hσ (A.branches b).splice.chart (A.branches b).left.component.tube
    (A.branches b).right.component.tube (A.branches b).inverse.left_alignment
    (A.branches b).inverse.right_alignment (A.branches b).splice.planes ℓ

/-- Transfer of a value-uniqueness statement to total families (intermediate). -/
theorem stripCover_uniqueness_of_valueUniqueness (C : TrineCoherentCorrectionFamily A hδ Csl)
    (b : TrineHeightBrokenConfigurations D) {ν₀ N : ℝ} (hN : C.neck ≤ N)
    (hU : ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N ≤ ℓ →
      ∀ y : Source (A.branches b).inverse ℓ,
        y ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region →
        y ∈ (C.right_inverse b ℓ h).range →
        offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
          (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
        ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * C.bound * ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ∧
          y = C.correction b ℓ h)
    (T : ∀ R : ℝ, SpatialStripTube I₃ (M := TrineProduct) δ (memberPlanes A b R))
    (sec : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 → Y)
    (Q : ∀ R : ℝ, Y →L[ℝ] StripW1p δ (memberPlanes A b R) 4)
    (sol : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4)
    (hagree : ∀ (R : ℝ) (h : C.neck ≤ R), N < R →
      T R = (originalPacket A b R (C.original_neck_le.trans h)).tube ∧
      sec R = offsetSection (A.branches b).inverse
        (originalPacket A b R (C.original_neck_le.trans h))
        (originalOffset A b R (C.original_neck_le.trans h)) ∧
      Q R = C.right_inverse b R h ∧ sol R = C.correction b R h) :
    ∀ R, N < R → ∀ y ∈ (T R).region, y ∈ (Q R).range → sec R y = 0 →
      ‖(T R).fullBoundedValue y‖ ≤ ν₀ → y = sol R := by
  intro R hR y hy hyQ hyz hyv
  have h : C.neck ≤ R := hN.trans hR.le
  obtain ⟨hT, hsec, hQ, hsol⟩ := hagree R h hR
  rw [hT] at hy hyv
  rw [hQ] at hyQ
  rw [hsec] at hyz
  rw [hsol]
  exact (hU R h hR.le y hy hyQ hyz hyv).2

/-- **Consumer fit, rate form.** For member `b` there are `ν₀ > 0` and `R₀ = N ≥ C.neck` such that, for
ANY total families `T`, `sec`, `Q`, `sol` (as in `stripCover_of_sliceCloseness`) that agree past `N` with the
retained original tube, the original offset section, the family's right inverse and its correction, the
hypothesis `huniq` of `stripCover_of_sliceCloseness` holds verbatim. -/
theorem exists_stripCover_uniqueness (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧
      ∀ (T : ∀ R : ℝ, SpatialStripTube I₃ (M := TrineProduct) δ (memberPlanes A b R))
        (sec : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 → Y)
        (Q : ∀ R : ℝ, Y →L[ℝ] StripW1p δ (memberPlanes A b R) 4)
        (sol : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4),
        (∀ (R : ℝ) (h : C.neck ≤ R), N < R →
          T R = (originalPacket A b R (C.original_neck_le.trans h)).tube ∧
          sec R = offsetSection (A.branches b).inverse
            (originalPacket A b R (C.original_neck_le.trans h))
            (originalOffset A b R (C.original_neck_le.trans h)) ∧
          Q R = C.right_inverse b R h ∧ sol R = C.correction b R h) →
        ∀ R, N < R → ∀ y ∈ (T R).region, y ∈ (Q R).range → sec R y = 0 →
          ‖(T R).fullBoundedValue y‖ ≤ ν₀ → y = sol R :=
  (exists_valueUniqueness C hrate b).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun T sec Q sol hagree ↦
      stripCover_uniqueness_of_valueUniqueness C b hN.1 hN.2 T sec Q sol hagree⟩

/-- **Consumer fit at the selected datum** (no hypothesis beyond the family; one `ν₀` and one `N` for all
members). -/
theorem exists_stripCover_uniqueness_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ b : TrineHeightBrokenConfigurations (F.data a),
      ∀ (T : ∀ R : ℝ, SpatialStripTube I₃ (M := TrineProduct) δ (memberPlanes A b R))
        (sec : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 → Y)
        (Q : ∀ R : ℝ, Y →L[ℝ] StripW1p δ (memberPlanes A b R) 4)
        (sol : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4),
        (∀ (R : ℝ) (h : C.neck ≤ R), N < R →
          T R = (originalPacket A b R (C.original_neck_le.trans h)).tube ∧
          sec R = offsetSection (A.branches b).inverse
            (originalPacket A b R (C.original_neck_le.trans h))
            (originalOffset A b R (C.original_neck_le.trans h)) ∧
          Q R = C.right_inverse b R h ∧ sol R = C.correction b R h) →
        ∀ R, N < R → ∀ y ∈ (T R).region, y ∈ (Q R).range → sec R y = 0 →
          ‖(T R).fullBoundedValue y‖ ≤ ν₀ → y = sol R :=
  (exists_valueUniqueness_uniform_of_originalLocalPacket ε hε hπ F a hPacket C).elim fun ν₀ hν ↦
    hν.2.elim fun N hN ↦ ⟨ν₀, hν.1, N, hN.1, fun b T sec Q sol hagree ↦
      stripCover_uniqueness_of_valueUniqueness C b hN.1 (hN.2 b) T sec Q sol hagree⟩

end JainFirst.Unconditional.CollarValueUniqueness.Trine
