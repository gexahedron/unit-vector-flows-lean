module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrier
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryQuotientLimits
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryEscapingBrokenLimit
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardQuotientRealChart
public import JainFirst.Native.StripQuotientLindelof
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compactify the exact original fixed-ended index-two cylindrical
quotient by its original matched rigid pairs. The topology is the
already-proved FaceCollars topology. Its boundary convergence is the
literal geometric two-strip predicate, not a condition defined by
entering a preassigned chart. -/

@[expose] public noncomputable section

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
set_option Elab.async false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryGlobalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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


local notation "Point" => (ℝ × ℝ)

local notation "Q" input:max output:max d:max => (selectedCylindricalIndexQuotient
  D j₀ j₁ hRange₀ hRange₁ selection input output d)

abbrev SelectedCylindricalIndexTwoInterior (input output : HamiltonianChord A L₀ L₁) :=
  ↥(Q input output 2)

/-- The boundary adds one face per compatible actual ordered pair of
rigid native orbits, with the entire original matching chord. -/
abbrev SelectedCylindricalIndexTwoFaces (input output : HamiltonianChord A L₀ L₁) :=
  Σ mid : HamiltonianChord A L₀ L₁, ↥(Q mid output 1) × ↥(Q input mid 1)

local notation "Interior" input:max output:max => (SelectedCylindricalIndexTwoInterior
  D j₀ j₁ hRange₀ hRange₁ selection input output)
local notation "Faces" input:max output:max => (SelectedCylindricalIndexTwoFaces
  D j₀ j₁ hRange₀ hRange₁ selection input output)

/-- On the interior: actual native translation quotient convergence.
At a face: original Floer convergence to that ordered representative
pair, independently of its two representative choices. -/
def selectedCylindricalIndexTwoConverges
    {input output : HamiltonianChord A L₀ L₁} (q : ℕ → Interior input output) :
    Interior input output ⊕ Faces input output → Prop
  | .inl y => Tendsto q atTop (𝓝 y)
  | .inr f =>
    ∃ (u : Strip A f.1 output) (v : Strip A input f.1)
      (hu : u.Nonstationary) (hv : v.Nonstationary),
      stripPoint A f.1 output ⟨u,hu⟩ = f.2.1.val ∧
        stripPoint A input f.1 ⟨v,hv⟩ = f.2.2.val ∧
        CylindricalNativeBrokenLimit (fun n ↦ (q n).val) u v

/-- Congruence of actual rigid pair representatives does not change the
geometric convergence predicate at the native face. -/
theorem selectedCylindricalIndexTwoConverges_face_iff
    {input output : HamiltonianChord A L₀ L₁} (q : ℕ → Interior input output)
    (f : Faces input output) (u : Strip A f.1 output) (v : Strip A input f.1)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hU : stripPoint A f.1 output ⟨u,hu⟩ = f.2.1.val)
    (hV : stripPoint A input f.1 ⟨v,hv⟩ = f.2.2.val) :
    selectedCylindricalIndexTwoConverges D j₀ j₁ hRange₀ hRange₁ selection q (.inr f) ↔
      CylindricalNativeBrokenLimit (fun n ↦ (q n).val) u v := by
  constructor
  · rintro ⟨u',v',hu',hv',hU',hV',hB⟩
    exact hB.change_limits hu' hv' hu hv (hU.trans hU'.symm) (hV.trans hV'.symm)
  · exact fun h ↦ ⟨u,v,hu,hv,hU,hV,h⟩

/-- Complete actual cylindrical compactification certificate: compact
Hausdorff first-countable one-manifold with boundary, the original
index-two interior embedded openly and densely, precisely the original
rigid pairs as its boundary, and the actual geometric convergence. -/
def SelectedCylindricalIndexTwoCompactificationAt
    (input output : HamiltonianChord A L₀ L₁) : Prop :=
  ∃ top : TopologicalSpace (Interior input output ⊕ Faces input output), letI := top
    ∃ charts : ChartedSpace (EuclideanHalfSpace 1) (Interior input output ⊕ Faces input output),
      letI := charts
      CompactSpace (Interior input output ⊕ Faces input output) ∧
      T2Space (Interior input output ⊕ Faces input output) ∧
      FirstCountableTopology (Interior input output ⊕ Faces input output) ∧
      IsOpenEmbedding (Sum.inl : Interior input output → Interior input output ⊕ Faces input output) ∧
      DenseRange (Sum.inl : Interior input output → Interior input output ⊕ Faces input output) ∧
      (𝓡∂ 1).boundary (Interior input output ⊕ Faces input output) =
        range (Sum.inr : Faces input output → Interior input output ⊕ Faces input output) ∧
      ∀ q : ℕ → Interior input output, ∀ c : Interior input output ⊕ Faces input output,
        Tendsto (Sum.inl ∘ q) atTop (𝓝 c) ↔
          selectedCylindricalIndexTwoConverges D j₀ j₁ hRange₀ hRange₁ selection q c

variable [SecondCountableTopology (Xₘ D)]

/-- Through the actual per-pair collar certificate, attach the original
fixed-ended regular index-two quotient to the full finite set of actual
ordered rigid pairs. The same compactly confined exhaustive profile is
used for both sequential compactness and broken-face uniqueness. -/
theorem exists_actual_selected_cylindrical_indexTwo_compactification
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (w : Strip A i o), range w.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (hRigidFinite : ∀ i o, (Q i o 1).Finite)
    (hPairCollars : ∀ {mid : HamiltonianChord A L₀ L₁}
      (u : Strip A mid output) (v : Strip A input mid), u.Nonstationary → v.Nonstationary →
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1 →
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1 →
      ∃ (L : ℝ) (O : Set (Floer.StripModuli input output)) (e : Ioi L ≃ₜ O) (ho : IsOpen O),
        O ⊆ Q input output 2 ∧
        ∀ q : ℕ → Floer.StripModuli input output,
          (let κ := cylindricalOnePairFaceCollars e ho
           Tendsto (κ.inl ∘ q) atTop (𝓝 (κ.inr ()))) ↔ CylindricalNativeBrokenLimit q u v) :
    SelectedCylindricalIndexTwoCompactificationAt D j₀ j₁ hRange₀ hRange₁ selection input output := by
  classical
  let T := Q input output 2
  let Y := Interior input output
  let F := Faces input output
  let cnv := selectedCylindricalIndexTwoConverges D j₀ j₁ hRange₀ hRange₁ selection
    (input := input) (output := output)
  let : LindelofSpace Y := stripModuli_subtype_lindelof A input output T
  let : Finite (HamiltonianChord A L₀ L₁) := hFinite
  let : ∀ m : HamiltonianChord A L₀ L₁, Finite (↥(Q m output 1) × ↥(Q input m 1)) := fun m ↦ by
    let : Finite ↥(Q m output 1) := (hRigidFinite m output).to_subtype
    let : Finite ↥(Q input m 1) := (hRigidFinite input m).to_subtype
    infer_instance
  let : Finite F := by dsimp [F,SelectedCylindricalIndexTwoFaces]; infer_instance
  have hClopen := isClopen_selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection hEI 2
    (exists_pos_levelIndex_eq_of_native_map_close D j₀ j₁ hRange₀ hRange₁ selection
      hEI hZero hL₀ hL₁ hC₀ hC₁ hTrans hK (fun (z : Strip A input output) ↦ hWindow z))
  have hYemb : IsOpenEmbedding (Subtype.val : Y → Floer.StripModuli input output) :=
    hClopen.2.isOpenEmbedding_subtypeVal
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  have hChart (q : Y) : ∃ U : Set Y, IsOpen U ∧ q ∈ U ∧ ∃ f : U → ℝ, IsOpenEmbedding f := by
    obtain ⟨w,hw,hTwo,hq⟩ := q.property
    obtain ⟨ψ,hψ⟩ := selected_indexTwo_actualQuotientRealChart D j₀ j₁ hRange₀ hRange₁ selection
      hZero hηr hL₀ hL₁ hReg w hw hTwo
    let ψR := ψ.transHomeomorph (Homeomorph.funUnique (Fin 1) ℝ)
    let U : Set Y := Subtype.val ⁻¹' ψR.source
    have hu : IsOpen U := ψR.open_source.preimage continuous_subtype_val
    have hqU : q ∈ U := by
      change q.val ∈ ψ.source
      rwa [← hq]
    let i (x : U) : ψR.source := ⟨x.val.val,x.property⟩
    have hi : IsOpenEmbedding i :=
      IsOpenEmbedding.of_comp i ψR.open_source.isOpenEmbedding_subtypeVal
        (hYemb.comp hu.isOpenEmbedding_subtypeVal)
    exact ⟨U,hu,hqU,ψR.source.domRestrict ψR ∘ i,ψR.isOpenEmbedding_restrict.comp hi⟩
  have pair (f : F) : ∃ (L : ℝ) (O : Set Y) (e : Ioi L ≃ₜ O) (ho : IsOpen O),
      ∀ q : ℕ → Y, cnv q (.inr f) ↔
        ∀ R : ℝ, ∀ᶠ n in atTop, ∃ l : Ioi L, R < l.val ∧ (e l).val = q n := by
    obtain ⟨u,hu,huOne,hU⟩ := f.2.1.property
    obtain ⟨v,hv,hvOne,hV⟩ := f.2.2.property
    obtain ⟨L,O,e,ho,hIncl,hBroken⟩ := hPairCollars u v hu hv huOne hvOne
    let lift (l : Ioi L) : Y := ⟨(e l).val,hIncl (e l).property⟩
    have hLift : IsOpenEmbedding lift :=
      IsOpenEmbedding.of_comp lift hYemb (ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
    let e' := hLift.isEmbedding.toHomeomorph
    refine ⟨L,range lift,e',hLift.isOpen_range,fun q ↦ ?_⟩
    have hConv := selectedCylindricalIndexTwoConverges_face_iff D j₀ j₁ hRange₀ hRange₁
      selection q f u v hu hv hU hV
    have hLong := tendsto_cylindricalOnePairFaceCollars_iff_long e ho (fun n ↦ (q n).val)
    change selectedCylindricalIndexTwoConverges D j₀ j₁ hRange₀ hRange₁ selection q (.inr f) ↔ _
    dsimp only at hLong
    rw [hConv,← hBroken,hLong]
    constructor
    · intro h R
      filter_upwards [h R] with n hn
      obtain ⟨l,hl,heq⟩ := hn
      exact ⟨l,hl,Subtype.ext heq⟩
    · intro h R
      filter_upwards [h R] with n hn
      obtain ⟨l,hl,heq⟩ := hn
      exact ⟨l,hl,congrArg Subtype.val heq⟩
  choose L O e ho hFace using pair
  let κ : FaceCollars Y F :=
    { radius := fun f ↦ Real.exp (-(L f))
      radius_pos := fun _ ↦ Real.exp_pos _
      image := O
      isOpen_image := ho
      chart := fun f ↦ (cylindricalNeckParameter (L f)).trans (e f) }
  have hRight (q : ℕ → Y) (f : F) :
      cnv q (.inr f) ↔ ∀ d, 0 < d → ∀ᶠ n in atTop, q n ∈ κ.tail f d := by
    let κ₁ := cylindricalOnePairFaceCollars (e f) (ho f)
    have h := tendsto_cylindricalOnePairFaceCollars_iff_long (e f) (ho f) q
    change Tendsto (κ₁.inl ∘ q) atTop (𝓝 (κ₁.inr ())) ↔ _ at h
    rw [κ₁.tendsto_inl_nhds_inr_iff] at h
    exact (hFace f q).trans h.symm
  have reps (q : ℕ → Y) : ∃ (w : ℕ → Strip A input output) (hw : ∀ n, (w n).Nonstationary),
      (∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2) ∧
      ∀ n, stripPoint A input output ⟨w n,hw n⟩ = (q n).val := by
    choose w hw hTwo hq using fun n ↦ (q n).property
    exact ⟨w,hw,hTwo,hq⟩
  have hSeq (q : ℕ → Y) : ∃ (σ : ℕ → ℕ) (f : Y ⊕ F), StrictMono σ ∧ cnv (q ∘ σ) f := by
    obtain ⟨w,hw,hTwo,hq⟩ := reps q
    by_cases hEscape : NoUnbrokenSubsequence D w hw
    · obtain ⟨C,m,u,v,_,hu,hv,huOne,hvOne,_,_,_,hB⟩ :=
        exists_actual_cylindricalBrokenLimit_of_indexTwo_escape D j₀ j₁ hRange₀ hRange₁ selection
          hEI hMass hReg hK hWindow hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds
          w hTwo hw hEscape
      let f : F := ⟨m,⟨stripPoint A m output ⟨u,hu⟩,u,hu,huOne,rfl⟩,
        ⟨stripPoint A input m ⟨v,hv⟩,v,hv,hvOne,rfl⟩⟩
      exact ⟨C.subsequence,.inr f,C.strictMono,u,v,hu,hv,rfl,rfl,
        fun n ↦ ⟨w (C.subsequence n),hw (C.subsequence n)⟩,fun n ↦ hq (C.subsequence n),hB⟩
    · unfold NoUnbrokenSubsequence at hEscape
      push Not at hEscape
      obtain ⟨σ,hσ,v,hv,hvlim⟩ := hEscape
      have hlim : Tendsto (fun n ↦ (q (σ n)).val) atTop (𝓝 (stripPoint A input output ⟨v,hv⟩)) := by
        simpa only [hq] using hvlim
      have hmem : stripPoint A input output ⟨v,hv⟩ ∈ T :=
        hClopen.1.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (q (σ n)).property)
      refine ⟨σ,.inl ⟨_,hmem⟩,hσ,?_⟩
      exact tendsto_subtype_rng.2 hlim
  have hUnique (q : ℕ → Y) (f g : Y ⊕ F) (hf : cnv q f) (hg : cnv q g) : f = g := by
    cases f with
    | inl a =>
      obtain ⟨u,hu,_,ha⟩ := a.property
      have hA : Tendsto (fun n ↦ (q n).val) atTop (𝓝 (stripPoint A input output ⟨u,hu⟩)) := by
        rw [ha]
        exact (continuous_subtype_val.tendsto a).comp (show Tendsto q atTop (𝓝 a) from hf)
      cases g with
      | inl b =>
        obtain ⟨v,hv,_,hb⟩ := b.property
        have hB : Tendsto (fun n ↦ (q n).val) atTop (𝓝 (stripPoint A input output ⟨v,hv⟩)) := by
          rw [hb]
          exact (continuous_subtype_val.tendsto b).comp (show Tendsto q atTop (𝓝 b) from hg)
        have hq := cylindrical_native_unbrokenLimit_unique hZero hDisc u v hu hv hA hB
        exact congrArg Sum.inl (Subtype.ext (ha.symm.trans (hq.symm.trans hb)))
      | inr b =>
        obtain ⟨v,z,hv,hz,_,_,hB⟩ := hg
        exact (cylindrical_nativeBrokenLimit_not_tendsto_unbroken hZero hDisc hv hz hB u hu hA).elim
    | inr a =>
      obtain ⟨u,v,hu,hv,hU,hV,hF⟩ := hf
      cases g with
      | inl b =>
        obtain ⟨z,hz,_,hb⟩ := b.property
        have hB : Tendsto (fun n ↦ (q n).val) atTop (𝓝 (stripPoint A input output ⟨z,hz⟩)) := by
          rw [hb]
          exact (continuous_subtype_val.tendsto b).comp (show Tendsto q atTop (𝓝 b) from hg)
        exact (cylindrical_nativeBrokenLimit_not_tendsto_unbroken hZero hDisc hu hv hF z hz hB).elim
      | inr b =>
        obtain ⟨u',v',hu',hv',hU',hV',hG⟩ := hg
        obtain ⟨w,hw,hTwo,hq⟩ := reps q
        obtain ⟨C,hC⟩ := exists_exhaustive_profiles_index_two D j₀ j₁ hRange₀ hRange₁ selection
          hEI hMass hReg hK hWindow hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds w hTwo
        have hEnergy := NativeCylindricalRigid.energy_eq_first_of_constant_index
          D j₀ j₁ hRange₀ hRange₁ selection hEI w hTwo
        obtain ⟨hm,hLeft,hRight⟩ := cylindrical_nativeBrokenLimit_unique_of_exactExhaustive
          D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ hC₀ hC₁ hZero hDisc hK
          (fun n ↦ ⟨w n,hw n⟩) hq (fun n ↦ hWindow (w n)) (fun n ↦ (hEnergy n).le)
          C hC u v hu hv u' v' hu' hv' hF hG
        apply congrArg Sum.inr
        apply Sigma.ext hm.symm
        cases a with
        | mk ma ar =>
          cases b with
          | mk mb br =>
            change mb = ma at hm
            subst mb
            apply heq_of_eq
            exact Prod.ext (Subtype.ext ((hU.symm.trans hLeft.symm).trans hU'))
              (Subtype.ext ((hV.symm.trans hRight.symm).trans hV'))
  exact κ.exists_compactification cnv hChart (fun _ _ ↦ Iff.rfl) hRight hUnique hSeq

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedCylindricalIndexTwoConverges_face_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedCylindricalIndexTwoConverges_face_iff

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_selected_cylindrical_indexTwo_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_actual_selected_cylindrical_indexTwo_compactification
