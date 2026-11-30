module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveModel
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveParity
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveModel
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveRadial
import all JainFirst.Floer.V5.Cards.Morse3Projective
import all JainFirst.Floer.V5.Cards.Morse3Transport
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate flags of the constructed actual projective Morse field

The field is the same `rp3SymmetricField` chosen by the invariant metric
construction. Its exact chart normal forms force the lower homogeneous
coordinates to vanish on each stable set. Reflection equivariance makes each
coordinate hyperplane invariant, so local vanishing propagates to the whole
stable set. No finiteness, Morse--Smale or trajectory-count premise is used.
-/

public noncomputable section

open Filter Function Projectivization Set TauCeti Topology
open scoped BigOperators ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- CE03/LI02/AD04, adaptation. Every point of the actual coordinate hyperplane is
fixed by the actual reflection of its missing homogeneous coordinate. -/
theorem projectiveReflection_fixed_of_not_mem_affineOpen {n : ℕ}
    (b : Fin (n + 1)) {x : ℙ ℝ (Fin (n + 1) → ℝ)} (hx : x ∉ affineOpen b) :
    projectiveReflection b x = x := by
  rw [projectiveReflection_apply]
  induction x using ind with | h v hv =>
  rw [mk_mem_affineOpen_iff, not_not] at hx
  rw [smul_mk]
  congr 1
  ext i
  rcases eq_or_ne i b with rfl | hi
  · simp [Pi.smul_apply', hx]
  · simp [Pi.smul_apply', Pi.mulSingle_eq_of_ne hi]

/-- CE03/LI02/AD04, adaptation. An actual reflection-equivariant adapted flow
preserves the complementary projective hyperplane, using uniqueness of flow at
the reflected coordinate critical point to exclude its other fixed component. -/
theorem projectiveFlow_not_mem_affineOpen {n : ℕ}
    {f : ℙ ℝ (Fin (n + 1) → ℝ) → ℝ}
    {X : (x : ℙ ℝ (Fin (n + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
    (hX : IsAdaptedPseudoGradient f X) (b : Fin (n + 1))
    (he : ∀ x, mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (projectiveReflection b) x (X x) = X (projectiveReflection b x))
    (hb : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f (Floer.V5.Morse3.coordinateLine b) = 0)
    {y : ℙ ℝ (Fin (n + 1) → ℝ)} (hy : y ∉ affineOpen b) (t : ℝ) :
    hX.flow t y ∉ affineOpen b := by
  intro hmem
  have hfix : projectiveReflection b (hX.flow t y) = hX.flow t y := by
    rw [← Floer.V5.Morse3.flow_apply hX hX (projectiveReflection b) he,
      projectiveReflection_fixed_of_not_mem_affineOpen b hy]
  have hq := projectiveReflection_fixed_in_affineOpen
    (by simpa only [projectiveReflection_apply] using hfix) hmem
  have hyq : y = Floer.V5.Morse3.coordinateLine b := by
    rw [← hX.flow_apply_of_mfderiv_eq_zero hb (-t), ← hq, ← Flow.map_add,
      neg_add_cancel, Flow.map_zero_apply]
  apply hy
  simp [hyq, Floer.V5.Morse3.coordinateLine]

/-- CE03/LI02/AD04, adaptation. The explicit local Morse chart still lies in its
actual affine projective chart after restricting its source. -/
theorem projectiveMomentLocalChart_source_subset {n : ℕ}
    {w : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hk : ∀ i, i ≠ k → w i ≠ w k) :
    (projectiveMomentLocalChart hk).toChart.source ⊆ affineOpen k := by
  rw [projectiveMomentLocalChart, MorseChart.restr_source,
    projectiveMomentMorseChart_source]
  exact inter_subset_left

/-- CE03/LI02/AD04, adaptation. Nonzero scaling and the nonzero radial factor make
vanishing of an exact local Morse coordinate equivalent to vanishing of the
corresponding actual affine projective coordinate. -/
theorem projectiveMomentLocalChart_coord_zero_iff {n : ℕ}
    {w : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hk : ∀ i, i ≠ k → w i ≠ w k) (y : ℙ ℝ (Fin (n + 1) → ℝ))
    (i : Fin (Module.finrank ℝ (Fin n → ℝ))) :
    (projectiveMomentLocalChart hk).coord ((projectiveMomentLocalChart hk).toChart y) i = 0 ↔
      affineChart k y (finCongr (Module.finrank_fin_fun ℝ) i) = 0 := by
  simp only [projectiveMomentLocalChart, MorseChart.restr_coord, MorseChart.restr_toChart,
    OpenPartialHomeomorph.restr_apply, projectiveMomentMorseChart_coord,
    projectiveMomentMorseChart_toChart, OpenPartialHomeomorph.coe_trans, comp_apply,
    coe_affineOpenPartialHomeomorph, projectiveMomentCoord_apply, radialChart_apply,
    Pi.smul_apply, smul_eq_mul]
  have hs := (projectiveMomentScale_pos hk
    (finCongr (Module.finrank_fin_fun ℝ) i)).ne'
  have hr : (√(1 + ∑ j, affineChart k y j ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  change projectiveMomentScale w k (finCongr (Module.finrank_fin_fun ℝ) i) *
    ((√(1 + ∑ j, affineChart k y j ^ 2))⁻¹ *
      affineChart k y (finCongr (Module.finrank_fin_fun ℝ) i)) = 0 ↔ _
  simp only [mul_eq_zero, hs, hr, false_or]

/-- CE03/LI02/AD04, adaptation. Inside the actual affine chart at `k`, a zero affine
coordinate is exactly membership of the corresponding projective hyperplane. -/
theorem affineChart_zero_iff_not_mem_affineOpen {n : ℕ} (k : Fin (n + 1))
    {y : ℙ ℝ (Fin (n + 1) → ℝ)} (hy : y ∈ affineOpen k) (j : Fin n) :
    affineChart k y j = 0 ↔ y ∉ affineOpen (k.succAbove j) := by
  induction y using ind with | h v hv =>
  rw [mk_mem_affineOpen_iff] at hy ⊢
  simp [affineChart_mk, div_eq_zero_iff, hy]

private theorem projectiveStable_subset_of_local {n : ℕ}
    {f : ℙ ℝ (Fin (n + 1) → ℝ) → ℝ}
    {X : (x : ℙ ℝ (Fin (n + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin n → ℝ) x}
    (hX : IsAdaptedPseudoGradient f X) {p : ℙ ℝ (Fin (n + 1) → ℝ)}
    (φ : MorseChart (Fin n → ℝ) f p)
    (hφ : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {C : Set (ℙ ℝ (Fin (n + 1) → ℝ))}
    (hflow : ∀ (y : ℙ ℝ (Fin (n + 1) → ℝ)), y ∈ C → ∀ t, hX.flow t y ∈ C)
    (hlocal : ∀ y ∈ φ.toChart.source,
      (∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0) → y ∈ C) :
    hX.flow.stableSet p ⊆ C := by
  obtain ⟨ε, hε, hiff⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  intro y hy
  have htend := Flow.mem_stableSet.1 hy
  have hsrc : ∀ᶠ t in atTop, hX.flow t y ∈ φ.toChart.source :=
    htend.eventually (φ.toChart.open_source.mem_nhds φ.mem_source)
  have hnorm : Tendsto (fun t ↦ ‖φ.coord (φ.toChart (hX.flow t y))‖) atTop (𝓝 0) := by
    simpa only [comp_def, φ.apply_self, map_zero, norm_zero] using
      ((φ.continuous_coord.norm.continuousAt.comp
        (φ.toChart.continuousAt φ.mem_source)).tendsto.comp htend)
  have hsmall : ∀ᶠ t in atTop, ‖φ.coord (φ.toChart (hX.flow t y))‖ < ε :=
    hnorm.eventually (gt_mem_nhds hε)
  obtain ⟨T, hTsrc, hTsmall⟩ := (hsrc.and hsmall).exists
  have hTstable : hX.flow T y ∈ hX.flow.stableSet p :=
    (Flow.apply_mem_stableSet_iff hX.flow T).2 hy
  have hTC : hX.flow T y ∈ C := hlocal _ hTsrc ((hiff _ hTsrc hTsmall).1 hTstable)
  have hback := hflow _ hTC (-T)
  simpa only [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] using hback

/-- CE03/LI02/AD04, adaptation. Each actual RP3 coordinate line is critical for
the fixed quadratic moment function. -/
theorem rp3_coordinateLine_critical (k : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) Floer.V5.Morse3.rp3Function
      (Floer.V5.Morse3.coordinateLine k) = 0 := by
  apply mem_criticalPoints_iff_mfderiv_eq_zero.1
  rw [Floer.V5.Morse3.rp3_criticalPoints]
  exact mem_range_self k

/-- CE03/LI02/AD04, adaptation. The negative local Morse coordinates at the `k`-th
actual RP3 critical point are precisely its lower homogeneous coordinates. -/
theorem rp3LocalChart_weight_neg_iff (k : Fin 4)
    (i : Fin (Module.finrank ℝ (Fin 3 → ℝ))) :
    (rp3LocalChart k).weight i < 0 ↔
      k.succAbove (finCongr (Module.finrank_fin_fun ℝ) i) < k := by
  simp only [rp3LocalChart, id_eq, projectiveMomentLocalChart, MorseChart.restr_weight,
    projectiveMomentMorseChart_weight]
  set b := k.succAbove (finCongr (Module.finrank_fin_fun ℝ) i)
  have hcast : (((k : ℕ) : ℝ) < ((b : ℕ) : ℝ)) ↔ k < b := by norm_cast
  split_ifs with h
  · have hkb := hcast.1 h
    simp [not_lt_of_ge hkb.le]
  · have hbk : b < k := lt_of_le_of_ne (not_lt.1 (fun h' ↦ h (hcast.2 h')))
      (Fin.succAbove_ne k _)
    simp [hbk]

/-- CE03/LI02/AD04, adaptation. The actual stable set of the same constructed
symmetric RP3 field lies in every lower-coordinate hyperplane. -/
theorem rp3SymmetricField_stable_not_mem_affineOpen (k b : Fin 4) (hbk : b < k)
    {y : ℙ ℝ (Fin 4 → ℝ)}
    (hy : y ∈ rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine k)) :
    y ∉ affineOpen b := by
  apply projectiveStable_subset_of_local rp3SymmetricField_adapted (rp3LocalChart k)
    (rp3SymmetricField_normalForm k) (C := (affineOpen b)ᶜ) ?_ ?_ hy
  · intro x hx t
    exact projectiveFlow_not_mem_affineOpen rp3SymmetricField_adapted b
      (rp3SymmetricField_reflection b) (rp3_coordinateLine_critical b) hx t
  · intro x hx hzero
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hbk.ne
    let i := (finCongr (Module.finrank_fin_fun ℝ)).symm j
    have hi : (rp3LocalChart k).weight i < 0 :=
      (rp3LocalChart_weight_neg_iff k i).2 (by simpa [i, hj] using hbk)
    have hc := hzero i hi
    have hcoord : affineChart k x j = 0 := by
      simpa only [rp3LocalChart, id_eq, i, Equiv.apply_symm_apply] using
        (projectiveMomentLocalChart_coord_zero_iff _ x i).1 hc
    simpa only [hj, Set.mem_compl_iff] using (affineChart_zero_iff_not_mem_affineOpen k
      (projectiveMomentLocalChart_source_subset _ hx) j).1 hcoord

/-- CE03/LI02/AD04, adaptation. A point converging to the `k`-th actual coordinate
critical point has nonzero `k`-th homogeneous coordinate: the complementary
closed invariant hyperplane cannot contain an orbit with that limit. -/
theorem rp3SymmetricField_stable_mem_affineOpen (k : Fin 4)
    {y : ℙ ℝ (Fin 4 → ℝ)}
    (hy : y ∈ rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine k)) :
    y ∈ affineOpen k := by
  by_contra hout
  have hflow : ∀ t, rp3SymmetricField_adapted.flow t y ∈ (affineOpen k)ᶜ := fun t ↦
    projectiveFlow_not_mem_affineOpen rp3SymmetricField_adapted k
      (rp3SymmetricField_reflection k) (rp3_coordinateLine_critical k) hout t
  exact (isOpen_affineOpen k).isClosed_compl.mem_of_tendsto
    (Flow.mem_stableSet.1 hy) (Eventually.of_forall hflow)
      (by simp [Floer.V5.Morse3.coordinateLine])

/-- CE03/LI02/AD04, adaptation. The actual stable cells of the same constructed
field are the standard projective flag cells, with their exact homogeneous
coordinate conditions. This uses convergence of every orbit to a critical
point, rather than an assumed stable-cell realization. -/
theorem rp3SymmetricField_mem_stableSet_iff (k : Fin 4) (y : ℙ ℝ (Fin 4 → ℝ)) :
    y ∈ rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine k) ↔
      y ∈ affineOpen k ∧ ∀ b : Fin 4, b < k → y ∉ affineOpen b := by
  refine ⟨fun hy ↦ ⟨rp3SymmetricField_stable_mem_affineOpen k hy,
    fun b hb ↦ rp3SymmetricField_stable_not_mem_affineOpen k b hb hy⟩, fun hy ↦ ?_⟩
  obtain ⟨p, hp, htend⟩ := rp3SymmetricField_adapted.exists_tendsto_atTop
    Floer.V5.Morse3.rp3_isMorse y
  have hpc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hp
  rw [Floer.V5.Morse3.rp3_criticalPoints] at hpc
  obtain ⟨a, rfl⟩ := hpc
  have hya := Flow.mem_stableSet.2 htend
  have hya0 := rp3SymmetricField_stable_mem_affineOpen a hya
  have hak : a ≤ k := le_of_not_gt fun hka ↦
    rp3SymmetricField_stable_not_mem_affineOpen a k hka hya hy.1
  have hka : k ≤ a := le_of_not_gt fun hak ↦ hy.2 a hak hya0
  obtain rfl := le_antisymm hak hka
  exact hya

/-- CE03/LI02/AD04, adaptation. The actual unstable set of the same constructed
symmetric RP3 field lies in every higher-coordinate hyperplane. -/
theorem rp3SymmetricField_unstable_not_mem_affineOpen (k b : Fin 4) (hkb : k < b)
    {y : ℙ ℝ (Fin 4 → ℝ)}
    (hy : y ∈ rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine k)) :
    y ∉ affineOpen b := by
  let hX := rp3SymmetricField_adapted.neg Floer.V5.Morse3.rp3_isMorse
  have he (a : Fin 4) (x : ℙ ℝ (Fin 4 → ℝ)) :
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (projectiveReflection a) x
        ((-rp3SymmetricField) x) = (-rp3SymmetricField) (projectiveReflection a x) := by
    simpa only [Pi.neg_apply, map_neg] using congrArg Neg.neg (rp3SymmetricField_reflection a x)
  have hnd :=
    Floer.V5.Morse3.rp3_isMorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (rp3_coordinateLine_critical k)
  let φ := (rp3LocalChart k).neg hnd
  rw [rp3SymmetricField_adapted.unstableSet_eq_stableSet_neg
    Floer.V5.Morse3.rp3_isMorse] at hy
  apply projectiveStable_subset_of_local hX φ
    ((rp3LocalChart k).coord_mfderiv_neg (rp3SymmetricField_normalForm k) hnd)
    (C := (affineOpen b)ᶜ) ?_ ?_ hy
  · intro x hx t
    exact projectiveFlow_not_mem_affineOpen hX b (he b)
      (mfderiv_neg_eq_zero_iff.2 (rp3_coordinateLine_critical b)) hx t
  · intro x hx hzero
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hkb.ne'
    let i := (finCongr (Module.finrank_fin_fun ℝ)).symm j
    have hnotneg : ¬(rp3LocalChart k).weight i < 0 := by
      rw [rp3LocalChart_weight_neg_iff]
      simpa [i, hj] using not_lt.2 hkb.le
    have hi : (rp3LocalChart k).weight i = 1 :=
      ((rp3LocalChart k).weight_eq_neg_one_or_eq_one i).resolve_left
        (fun h ↦ hnotneg (by rw [h]; norm_num))
    have hi' : φ.weight i < 0 := by
      simp only [φ, MorseChart.neg_weight, Pi.neg_apply, hi]
      norm_num
    have hc := hzero i hi'
    have hx' : x ∈ (rp3LocalChart k).toChart.source := by
      simpa only [φ, MorseChart.neg_toChart] using hx
    have hc' : (rp3LocalChart k).coord ((rp3LocalChart k).toChart x) i = 0 := by
      simpa only [φ, MorseChart.neg_coord, MorseChart.neg_toChart] using hc
    have hcoord : affineChart k x j = 0 := by
      simpa only [rp3LocalChart, id_eq, i, Equiv.apply_symm_apply] using
        (projectiveMomentLocalChart_coord_zero_iff _ x i).1 hc'
    simpa only [hj, Set.mem_compl_iff] using (affineChart_zero_iff_not_mem_affineOpen k
      (projectiveMomentLocalChart_source_subset _ hx') j).1 hcoord

/-- CE03/LI02/AD04, adaptation. A point converging backwards to the `k`-th actual
coordinate critical point has nonzero `k`-th homogeneous coordinate. -/
theorem rp3SymmetricField_unstable_mem_affineOpen (k : Fin 4)
    {y : ℙ ℝ (Fin 4 → ℝ)}
    (hy : y ∈ rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine k)) :
    y ∈ affineOpen k := by
  by_contra hout
  have hflow : ∀ t, rp3SymmetricField_adapted.flow t y ∈ (affineOpen k)ᶜ := fun t ↦
    projectiveFlow_not_mem_affineOpen rp3SymmetricField_adapted k
      (rp3SymmetricField_reflection k) (rp3_coordinateLine_critical k) hout t
  exact (isOpen_affineOpen k).isClosed_compl.mem_of_tendsto
    (Flow.mem_unstableSet.1 hy) (Eventually.of_forall hflow)
      (by simp [Floer.V5.Morse3.coordinateLine])

/-- CE03/LI02/AD04, adaptation. The actual unstable cells of the same constructed
field are the opposite standard projective flag cells. -/
theorem rp3SymmetricField_mem_unstableSet_iff (k : Fin 4) (y : ℙ ℝ (Fin 4 → ℝ)) :
    y ∈ rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine k) ↔
      y ∈ affineOpen k ∧ ∀ b : Fin 4, k < b → y ∉ affineOpen b := by
  refine ⟨fun hy ↦ ⟨rp3SymmetricField_unstable_mem_affineOpen k hy,
    fun b hb ↦ rp3SymmetricField_unstable_not_mem_affineOpen k b hb hy⟩, fun hy ↦ ?_⟩
  obtain ⟨p, hp, htend⟩ := rp3SymmetricField_adapted.exists_tendsto_atBot
    Floer.V5.Morse3.rp3_isMorse y
  have hpc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hp
  rw [Floer.V5.Morse3.rp3_criticalPoints] at hpc
  obtain ⟨a, rfl⟩ := hpc
  have hya := Flow.mem_unstableSet.2 htend
  have hya0 := rp3SymmetricField_unstable_mem_affineOpen a hya
  have hka : k ≤ a := le_of_not_gt fun hak ↦
    rp3SymmetricField_unstable_not_mem_affineOpen a k hak hya hy.1
  have hak : a ≤ k := le_of_not_gt fun hka ↦ hy.2 a hka hya0
  obtain rfl := le_antisymm hak hka
  exact hya

/-- CE03/LI02/AD04, adaptation. The two explicit homogeneous representatives of
the actual adjacent midpoint slices. The Boolean chooses the relative sign. -/
@[expose] def rp3AdjacentVector (k : Fin 3) (s : Bool) : Fin 4 → ℝ :=
  Pi.single k.castSucc 1 + (if s then (-1 : ℝ) else 1) • Pi.single k.succ 1

/-- CE03/LI02/AD04, adaptation. Each displayed midpoint representative is an
actual nonzero homogeneous vector. -/
theorem rp3AdjacentVector_ne_zero (k : Fin 3) (s : Bool) : rp3AdjacentVector k s ≠ 0 := by
  intro h
  have hi := congrFun h k.castSucc
  have hne := k.castSucc_lt_succ.ne
  cases s <;> simp [rp3AdjacentVector, hne] at hi

/-- CE03/LI02/AD04, adaptation. An actual projective point for each of the two
relative signs in the coordinate line of an adjacent critical pair. -/
@[expose] def rp3AdjacentPoint (k : Fin 3) (s : Bool) : ℙ ℝ (Fin 4 → ℝ) :=
  mk ℝ (rp3AdjacentVector k s) (rp3AdjacentVector_ne_zero k s)

/-- CE03/LI02/AD04, adaptation. The displayed actual midpoint point has precisely
the two homogeneous coordinates of its adjacent critical pair nonzero. -/
theorem rp3AdjacentPoint_mem_affineOpen_iff (k : Fin 3) (s : Bool) (b : Fin 4) :
    rp3AdjacentPoint k s ∈ affineOpen b ↔ b = k.castSucc ∨ b = k.succ := by
  fin_cases k <;> fin_cases b <;> cases s <;>
    norm_num [rp3AdjacentPoint, mk_mem_affineOpen_iff, rp3AdjacentVector, Pi.single_apply]

/-- CE03/LI02/AD04, adaptation. The actual RP3 critical values are their coordinate
indices. -/
theorem rp3_coordinateLine_value (k : Fin 4) :
    Floer.V5.Morse3.rp3Function (Floer.V5.Morse3.coordinateLine k) = ((k : ℕ) : ℝ) := by
  simp only [Floer.V5.Morse3.rp3Function, Floer.V5.Morse3.coordinateLine,
    projectiveMomentFunction_mk_single]

/-- CE03/LI02/AD04, adaptation. Each displayed actual point has the required
midpoint value of its adjacent critical pair. -/
theorem rp3Function_adjacentPoint (k : Fin 3) (s : Bool) :
    Floer.V5.Morse3.rp3Function (rp3AdjacentPoint k s) = ((k : ℕ) : ℝ) + 1 / 2 := by
  rw [rp3AdjacentPoint, Floer.V5.Morse3.rp3Function_mk]
  fin_cases k <;> cases s <;>
    norm_num [rp3AdjacentVector, Fin.sum_univ_four, Pi.single_apply]

/-- CE03/LI02/AD04, adaptation. Both explicit points belong to the actual
trajectory slice of the same constructed field, by its proved exact flag cells. -/
theorem rp3AdjacentPoint_mem_slice (k : Fin 3) (s : Bool) :
    rp3AdjacentPoint k s ∈ rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ) (Floer.V5.Morse3.coordinateLine k.castSucc) := by
  apply rp3SymmetricField_adapted.mem_morseTrajectorySlice.2
  refine ⟨(rp3SymmetricField_mem_unstableSet_iff _ _).2 ⟨?_, ?_⟩,
    (rp3SymmetricField_mem_stableSet_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · exact (rp3AdjacentPoint_mem_affineOpen_iff k s _).2 (Or.inr rfl)
  · intro b hb
    rw [rp3AdjacentPoint_mem_affineOpen_iff]
    rintro (rfl | rfl)
    · exact not_lt_of_ge k.castSucc_lt_succ.le hb
    · exact lt_irrefl _ hb
  · exact (rp3AdjacentPoint_mem_affineOpen_iff k s _).2 (Or.inl rfl)
  · intro b hb
    rw [rp3AdjacentPoint_mem_affineOpen_iff]
    rintro (rfl | rfl)
    · exact lt_irrefl _ hb
    · exact not_lt_of_ge k.castSucc_lt_succ.le hb
  · rw [rp3Function_adjacentPoint, rp3_coordinateLine_value, rp3_coordinateLine_value]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

private theorem rp3AdjacentPoint_of_mem_slice (k : Fin 3) (y : ℙ ℝ (Fin 4 → ℝ))
    (hy : y ∈ rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ) (Floer.V5.Morse3.coordinateLine k.castSucc)) :
    ∃ s : Bool, rp3AdjacentPoint k s = y := by
  induction y using ind with | h v hv =>
  obtain ⟨hu, hs, hlevel⟩ := rp3SymmetricField_adapted.mem_morseTrajectorySlice.1 hy
  rw [rp3SymmetricField_mem_unstableSet_iff] at hu
  rw [rp3SymmetricField_mem_stableSet_iff] at hs
  have hvi : v k.castSucc ≠ 0 := by simpa only [mk_mem_affineOpen_iff] using hs.1
  have hrest (j : Fin 4) (hji : j ≠ k.castSucc) (hjz : j ≠ k.succ) : v j = 0 := by
    have hjout : mk ℝ v hv ∉ affineOpen j := by
      by_cases hlt : j < k.castSucc
      · exact hs.2 j hlt
      · exact hu.2 j (by
          have : k.val + 1 < j.val := by
            simp only [Fin.lt_def, Fin.val_castSucc] at hlt hji hjz ⊢
            have hji' : j.val ≠ k.val := fun h ↦ hji (Fin.ext h)
            have hjz' : j.val ≠ k.val + 1 := fun h ↦ hjz (Fin.ext h)
            omega
          exact this)
    simpa only [mk_mem_affineOpen_iff, not_not] using hjout
  have hsum : ∑ j : Fin 4, v j ^ 2 = v k.castSucc ^ 2 + v k.succ ^ 2 := by
    apply Finset.sum_eq_add_of_mem k.castSucc k.succ (by simp) (by simp)
      k.castSucc_lt_succ.ne
    rintro j _ ⟨hji, hjz⟩
    rw [hrest j hji hjz, zero_pow (by decide)]
  have hweighted : ∑ j : Fin 4, ((j : ℕ) : ℝ) * v j ^ 2 =
      ((k : ℕ) : ℝ) * v k.castSucc ^ 2 + (((k : ℕ) : ℝ) + 1) * v k.succ ^ 2 := by
    rw [Finset.sum_eq_add_of_mem k.castSucc k.succ (by simp) (by simp)
      k.castSucc_lt_succ.ne]
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    · rintro j _ ⟨hji, hjz⟩
      rw [hrest j hji hjz, zero_pow (by decide), mul_zero]
  have hden : v k.castSucc ^ 2 + v k.succ ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hvi, sq_nonneg (v k.succ)]
  rw [Floer.V5.Morse3.rp3Function_mk, hsum, hweighted,
    rp3_coordinateLine_value, rp3_coordinateLine_value] at hlevel
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hlevel
  have hmul := (div_eq_iff hden).1 hlevel
  have hsq : v k.succ ^ 2 = v k.castSucc ^ 2 := by nlinarith [hmul]
  obtain ⟨s, hsign⟩ : ∃ s : Bool,
      v k.succ = (if s then (-1 : ℝ) else 1) * v k.castSucc := by
    rcases eq_or_eq_neg_of_sq_eq_sq (v k.succ) (v k.castSucc) hsq with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩
  refine ⟨s, ?_⟩
  symm
  rw [rp3AdjacentPoint, mk_eq_mk_iff']
  refine ⟨v k.castSucc, funext fun j ↦ ?_⟩
  have hne := k.castSucc_lt_succ.ne
  rcases eq_or_ne j k.castSucc with rfl | hji
  · cases s <;> simp [rp3AdjacentVector, hne]
  rcases eq_or_ne j k.succ with rfl | hjz
  · cases s <;> simp_all [rp3AdjacentVector]
  · cases s <;> simp [rp3AdjacentVector, hji, hjz, hrest j hji hjz]

private theorem rp3AdjacentPoint_injective (k : Fin 3) : Injective (rp3AdjacentPoint k) := by
  intro s t h
  rw [rp3AdjacentPoint, rp3AdjacentPoint, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hi := congrFun ha k.castSucc
  have hz := congrFun ha k.succ
  have hne := k.castSucc_lt_succ.ne
  simp only [rp3AdjacentVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    mul_zero, add_zero, zero_add, mul_one] at hi hz
  cases s <;> cases t <;> norm_num [rp3AdjacentVector, Pi.single_apply, hne, hne.symm] at hi hz ⊢
    <;> linarith

/-- CE03/LI02/AD04, adaptation. The actual adjacent midpoint trajectory slice of
the same constructed symmetric field is exhaustively equivalent to two signs. -/
def rp3SymmetricField_adjacentSliceEquivBool (k : Fin 3) :
    rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ) (Floer.V5.Morse3.coordinateLine k.castSucc) ≃
        Bool :=
  (Equiv.ofBijective
    (fun s : Bool ↦ ⟨rp3AdjacentPoint k s, rp3AdjacentPoint_mem_slice k s⟩)
    ⟨fun s t h ↦ rp3AdjacentPoint_injective k (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨s, hs⟩ := rp3AdjacentPoint_of_mem_slice k y.val y.property
        exact ⟨s, Subtype.ext hs⟩⟩).symm

/-- CE03/LI02/AD04, adaptation. Every actual adjacent slice of the same constructed
field is finite, from its actual exhaustive equivalence to the two signs. -/
theorem rp3SymmetricField_adjacentSlice_finite (k : Fin 3) :
    Finite (rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ) (Floer.V5.Morse3.coordinateLine k.castSucc)) :=
  Finite.of_equiv Bool (rp3SymmetricField_adjacentSliceEquivBool k).symm

/-- CE03/LI02/AD04, adaptation. The actual finite adjacent slice has exactly two
points. No cardinal convention for an infinite set enters this count. -/
theorem rp3SymmetricField_adjacentSlice_card (k : Fin 3) :
    Nat.card (rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ) (Floer.V5.Morse3.coordinateLine k.castSucc)) = 2 := by
  simpa using Nat.card_congr (rp3SymmetricField_adjacentSliceEquivBool k)

/-- CE03/LI02/AD04, adaptation. All adjacent actual unary Morse counts vanish
modulo two for this same constructed field, with independently proved finite
fibres and their exact cardinality two. -/
theorem rp3SymmetricField_adjacentSlice_count_zero (k : Fin 3) :
    (Nat.card (rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine k.succ)
      (Floer.V5.Morse3.coordinateLine k.castSucc)) : ZMod 2) = 0 := by
  exact (congrArg (fun n : ℕ ↦ (n : ZMod 2))
    (rp3SymmetricField_adjacentSlice_card k)).trans (ZMod.natCast_self 2)

end JainFirst.PaperFaithful.Pearl2
