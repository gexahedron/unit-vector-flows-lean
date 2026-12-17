module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryEscaping
public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence

/-! The two rigid profiles already produced by the actual escaping
cylindrical sequence are its literal geometric broken limit. The
centre/length and identified full endpoints are from that very chain.
No further diagonal extraction or choice of profile is used. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryEscapingBrokenLimitExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "Point" => ℝ × ℝ

/-- Re-express a strip at equal full chords, not at an endpoint point
or an independently chosen Hamiltonian path. -/
def cylindricalStripAtEqualChords
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁} (hi : i₀ = i₁) (ho : o₀ = o₁)
    (w : Strip A i₀ o₀) : Strip A i₁ o₁ := hi ▸ ho ▸ w

@[simp] theorem cylindricalStripAtEqualChords_map
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁} (hi : i₀ = i₁) (ho : o₀ = o₁)
    (w : Strip A i₀ o₀) : (cylindricalStripAtEqualChords (D := D) hi ho w).map = w.map := by
  subst i₁
  subst o₁
  rfl

@[simp] theorem cylindricalStripAtEqualChords_energy
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁} (hi : i₀ = i₁) (ho : o₀ = o₁)
    (w : Strip A i₀ o₀) : (cylindricalStripAtEqualChords (D := D) hi ho w).energy = w.energy := by
  subst i₁
  subst o₁
  rfl

private theorem cylindricalStripAtEqualChords_nonstationary
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁} (hi : i₀ = i₁) (ho : o₀ = o₁)
    (w : Strip A i₀ o₀) (h : w.Nonstationary) :
    (cylindricalStripAtEqualChords (D := D) hi ho w).Nonstationary := by
  subst i₁
  subst o₁
  exact h

private theorem cylindricalStripAtEqualChords_levelIndex
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁} (hi : i₀ = i₁) (ho : o₀ = o₁)
    (w : Strip A i₀ o₀) :
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection (cylindricalStripAtEqualChords (D := D) hi ho w) =
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection w := by
  subst i₁
  subst o₁
  rfl

private theorem using_last_eq_succ (n : ℕ) (h : n = 1) :
    Fin.last n = (⟨0, by omega⟩ : Fin n).succ := by
  apply Fin.ext
  exact h

private theorem cylindrical_sum_two_levels (n : ℕ) (h : n = 1) (f : Fin (n+1) → ℝ) :
    (∑ i, f i) = f 0 + f (Fin.last n) := by
  subst n
  exact Fin.sum_univ_two f

/-- The selected first and last profiles themselves are the broken
limit in the geometric convergence predicate used by the same-family
collar. The endpoints are full original Hamiltonian chords; the attached
map equalities expose the literal profile readout for weights and classes. -/
theorem ExhaustiveProfiles.stripBrokenConverges_of_rigidTwo
    {input output : HamiltonianChord A L₀ L₁} (w : ℕ → Strip A input output)
    (C : ExhaustiveProfiles D w) (hTwo : C.length = 1)
    (hLevel : ∀ i, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (C.profile i).strip = 1)
    (hEnergy : C.toMatchedChain.energy = (w 0).energy)
    (hConst : ∀ n, (w n).energy = (w 0).energy) :
    ∃ (mid : HamiltonianChord A L₀ L₁) (u : Strip A mid output) (v : Strip A input mid),
      u.Nonstationary ∧ v.Nonstationary ∧
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1 ∧
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1 ∧
      u.map = (C.profile 0).strip.map ∧ v.map = (C.profile (Fin.last C.length)).strip.map ∧
      StripBrokenConverges A (w ∘ C.subsequence) u v := by
  let L : Fin (C.length+1) := 0
  let R : Fin (C.length+1) := Fin.last C.length
  let i : Fin C.length := ⟨0,by omega⟩
  have hL : i.castSucc = L := rfl
  have hR : i.succ = R := (using_last_eq_succ C.length hTwo).symm
  have hRL : L < R := by
    change 0 < C.length
    omega
  have hMiddle : (C.profile R).output = (C.profile L).input := by
    have h := (C.matched i).symm
    rwa [hL,hR] at h
  let mid := (C.profile L).input
  let u := cylindricalStripAtEqualChords (D := D) rfl C.output_eq (C.profile L).strip
  let v := cylindricalStripAtEqualChords (D := D) C.input_eq hMiddle (C.profile R).strip
  have hu : u.map = (C.profile L).strip.map := cylindricalStripAtEqualChords_map (D := D) _ _ _
  have hv : v.map = (C.profile R).strip.map := cylindricalStripAtEqualChords_map (D := D) _ _ _
  have hE : u.energy+v.energy = (w 0).energy := by
    have h := cylindrical_sum_two_levels C.length hTwo (fun i ↦ (C.profile i).strip.energy)
    change C.toMatchedChain.energy = _ at h
    simpa only [u,v,cylindricalStripAtEqualChords_energy] using h.symm.trans hEnergy
  refine ⟨mid,u,v,cylindricalStripAtEqualChords_nonstationary (D := D) _ _ _ (C.nonstationary L),
    cylindricalStripAtEqualChords_nonstationary (D := D) _ _ _ (C.nonstationary R),
    (cylindricalStripAtEqualChords_levelIndex D j₀ j₁ hRange₀ hRange₁ selection _ _ _).trans (hLevel L),
    (cylindricalStripAtEqualChords_levelIndex D j₀ j₁ hRange₀ hRange₁ selection _ _ _).trans (hLevel R),
    hu,hv,?_⟩
  let c (n : ℕ) := (C.center L n+C.center R n)/2
  let ℓ (n : ℕ) := (C.center R n-C.center L n)/2
  have hℓ : Tendsto ℓ atTop atTop := by
    simpa only [ℓ,div_eq_mul_inv,mul_comm] using ((C.ordered L R hRL).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2⁻¹))
  have hl (n : ℕ) : c n-ℓ n = C.center L n := by dsimp [c,ℓ]; ring
  have hr (n : ℕ) : c n+ℓ n = C.center R n := by dsimp [c,ℓ]; ring
  refine ⟨c,ℓ,hℓ,?_,?_⟩
  · intro K hK _
    obtain ⟨b,hb⟩ := (hK.image continuous_fst.abs).bddAbove
    have hBounds (z : Point) (hz : z ∈ K) : z.1 ∈ Icc (-b) b :=
      abs_le.mp (hb (mem_image_of_mem _ hz))
    have body (i : Fin (C.length+1)) :
        TendstoUniformlyOn (fun n z ↦ stripMap ((w ∘ C.subsequence) n).map (z+(C.center i n,0)))
          (stripMap (C.profile i).strip.map) atTop K := by
      refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ ?_)
      filter_upwards [(C.profile i).eventually_physical_body_close (C.concentration_empty i) b ε hε]
        with n hn z hz
      have hh := hn z.1 (hBounds z hz) (chordParameter z.2)
      rw [dist_comm] at hh
      simpa only [stripMap,Strip.slice,ContinuousMap.curry_apply,Prod.fst_add,Prod.snd_add,add_zero] using hh
    exact ⟨by simpa only [hl,hu] using body L,by simpa only [hr,hv] using body R⟩
  · simpa only [Function.comp_apply,hConst,hE] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (w 0).energy) atTop (𝓝 (w 0).energy))

/-- The escaping half of the paper boundary characterization in the
literal geometric convergence relation used by the closed collar:
every escaping full-index-two sequence has the original ordered rigid
pair as a broken limit on its certified subsequence. -/
theorem exists_actual_cylindricalBrokenLimit_of_indexTwo_escape
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (z : Strip A i o), range z.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (hNon : ∀ n, (w n).Nonstationary) (hEscape : NoUnbrokenSubsequence D w hNon) :
    ∃ (C : ExhaustiveProfiles D w) (mid : HamiltonianChord A L₀ L₁)
      (u : Strip A mid output) (v : Strip A input mid),
      C.length = 1 ∧ u.Nonstationary ∧ v.Nonstationary ∧
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1 ∧
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1 ∧
      u.map = (C.profile 0).strip.map ∧ v.map = (C.profile (Fin.last C.length)).strip.map ∧
      C.toMatchedChain.energy = (w 0).energy ∧
      StripBrokenConverges A (w ∘ C.subsequence) u v := by
  obtain ⟨C,hN,hI,hE⟩ := exists_two_rigid_profiles_of_no_unbroken_subsequence
    D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg hCompact hWindow hZero
    hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds w hTwo hNon hEscape
  have hConst := NativeCylindricalRigid.energy_eq_first_of_constant_index
    D j₀ j₁ hRange₀ hRange₁ selection hEI w hTwo
  obtain ⟨mid,u,v,hum,hvm,hui,hvi,hu,hv,hB⟩ :=
    ExhaustiveProfiles.stripBrokenConverges_of_rigidTwo
      D j₀ j₁ hRange₀ hRange₁ selection w C hN hI hE hConst
  exact ⟨C,mid,u,v,hN,hum,hvm,hui,hvi,hu,hv,hE,hB⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ExhaustiveProfiles.stripBrokenConverges_of_rigidTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ExhaustiveProfiles.stripBrokenConverges_of_rigidTwo

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindricalBrokenLimit_of_indexTwo_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_cylindricalBrokenLimit_of_indexTwo_escape
