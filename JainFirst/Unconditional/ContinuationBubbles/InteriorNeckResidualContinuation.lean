module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualCompact
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualMass
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-! The actual continuation equation either has small residual native
mass on an isolated interior neck or supplies a quantitative positive
local energy charge away from the child's own scale. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy ContinuationRemovable
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- For literal original continuation maps, a long interior annulus with
one exterior anchor either has small total original mass (including the
bounded horizontal source contribution), or contains a genuinely charged
ball of radius one quarter of its distance to the child centre. All
comparisons use the same exact continuation datum. -/
theorem exists_native_interior_neck_residual_small_or_charged
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p : M} (hp : p ∈ K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η > 0, ∃ δ > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I 3 v V → MapsTo v V K → (∀ z ∈ V, LocalContinuationEquation D v z) →
      ∀ {c : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
      MapsTo L (interiorNeckAnnulus c (a/2) (2*b)) V →
      IntegrableOn (localContinuationDensity D v ∘ L) (interiorNeckAnnulus c (a/2) (2*b)) →
      dist (e (L (c+(b : ℂ)),v (L (c+(b : ℂ))))) (e (s,p)) < η →
      (volume.real (interiorNeckAnnulus c a b) +
        (∫ z in interiorNeckAnnulus c a b, localContinuationDensity D v (L z)) < θ) ∨
      ∃ z ∈ interiorNeckAnnulus c a b,
        δ ≤ volume.real (ball z (‖z-c‖/4)) +
          (∫ w in ball z (‖z-c‖/4), localContinuationDensity D v (L w)) := by
  let J := continuationPhysicalGraphACS hω.2 D
  let Kgraph := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) (hA.prod hK)
  let base : U := ⟨(s,p),hKU ⟨hs,hp⟩⟩
  let Ω : SmoothTwoForm IG (R2 × M) := (graphPlaneForm co hco.ne').prod form
  have hΩ : Ω.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hω
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun x hx a ha ↦ hTame x hx a ha)
  let eU : U → W := e ∘ Subtype.val
  have heU : IsEmbedding eU := he.comp Topology.IsEmbedding.subtypeVal
  have heiU : IsImmersion IG 𝓘(ℝ,W) ∞ eU :=
    isImmersion_comp_subtypeVal_iff.2 (fun x _ ↦ hei.isImmersionAt x)
  let KU : Set U := Subtype.val ⁻¹' Kgraph
  have hKUeq : Subtype.val '' KU = Kgraph := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hz; exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
  have hKUc : IsCompact KU := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hKUeq ▸ hA.prod hK)
  obtain ⟨C,hC,C',hC',hCmp⟩ := exists_interior_tame_graph_native_pairing_equiv D Ω J U
    (fun x hx a ha ↦ hTame x hx a ha) hKUc
  obtain ⟨η,hη,δ,hδ,hAlternative⟩ := exists_interior_neck_small_area_or_charged_ball
    (hΩ.mpullback_subtype_val U) hJU heU heiU hKUc base (div_pos hθ hC)
  refine ⟨η,hη,δ/C',div_pos hδ hC',?_⟩
  intro v V hV hVA hv hvK hEq c a b ha hab hWide hInt hAnchor
  let T := interiorNeckAnnulus c (a/2) (2*b)
  let S := interiorNeckAnnulus c a b
  let O := L ⁻¹' V
  let wR := openGraphLift U base (fixedPhysicalGraph v)
  let w := wR ∘ L
  have hO : IsOpen O := hV.preimage Complex.equivRealProdCLM.continuous
  have hvU : MapsTo (fixedPhysicalGraph v) V U := fun z hz ↦ hKU ⟨hVA hz,hvK hz⟩
  have hwR : ContMDiffOn IR IG 3 wR V :=
    openGraphLift_smooth_on U base (contMDiff_id.contMDiffOn.prodMk hv) hvU
  have hL : ContMDiff IC IR 3 L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC IG 3 w O := hwR.comp hL.contMDiffOn (fun _ hz ↦ hz)
  have hRead (z : ℂ) (hz : z ∈ O) : (w z : R2 × M) = (L z,v (L z)) :=
    openGraphLift_read U base (fixedPhysicalGraph v) (hvU hz)
  have hKmap : MapsTo w O KU := by
    intro z hz
    change (w z : R2 × M) ∈ Kgraph
    rw [hRead z hz]
    exact ⟨hVA hz,hvK hz⟩
  have hVD (z : ℂ) (hz : z ∈ O) : MDifferentiableAt IR I v (L z) :=
    (hv.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
  have hCR (z : ℂ) (hz : z ∈ O) : mfderiv IC IG w z Complex.I =
      JU (w z) (mfderiv IC IG w z (1 : ℂ)) := by
    have hWR := (hwR.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
    have hMem : ∀ᶠ x in 𝓝 (L z), fixedPhysicalGraph v x ∈ U :=
      Filter.mem_of_superset (hV.mem_nhds hz) (fun _ h ↦ hvU h)
    exact complexify_graph_CR hWR (openGraphLift_preserves_graph_equation U base hMem
      (local_physical_graph_equation hω.2 (hVD z hz) (hEq _ hz)))
  have hBoth (z : ℂ) (hz : z ∈ O) :
      1 + localContinuationDensity D v (L z) ≤ C * boundaryAreaDensity ΩU w univ z ∧
      boundaryAreaDensity ΩU w univ z ≤ C' * (1 + localContinuationDensity D v (L z)) := by
    have hReadN : (Subtype.val : U → R2 × M) ∘ w =ᶠ[𝓝 z] fixedPhysicalGraph v ∘ L :=
      eventually_of_mem (hO.mem_nhds hz) (fun x hx ↦ hRead x hx)
    have hd0 : mfderiv IC IG w z (1 : ℂ) =
        mfderiv IC IG (fixedPhysicalGraph v ∘ L) z (1 : ℂ) := by
      have h := DFunLike.congr_fun (hReadN.mfderiv_eq (I := IC) (I' := IG)) (1 : ℂ)
      erw [Manifold.mfderiv_subtype_val_comp_apply] at h
      exact h
    have hd : Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderiv IC IG w z (1 : ℂ)) =
        ((1,0),mfderiv IR I v (L z) (1,0)) := by
      erw [Manifold.tangentSpaceOpenEquiv_apply,hd0]
      exact mfderiv_fixedPhysicalGraph_complex (hVD z hz) (1 : ℂ)
    have h := hCmp (w z) (hKmap hz) (mfderiv IC IG w z (1 : ℂ))
    change
      let q := Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderiv IC IG w z (1 : ℂ))
      let Q := (q.1.1 ^ 2 + q.1.2 ^ 2) + form.eval₂ (w z : R2 × M).2 q.2
        (D.complexStructure.tangentEndomorphism (w z : R2 × M) q.2)
      Q ≤ C * ΩU.eval₂ (w z) (mfderiv IC IG w z (1 : ℂ)) (JU (w z) (mfderiv IC IG w z (1 : ℂ))) ∧
      ΩU.eval₂ (w z) (mfderiv IC IG w z (1 : ℂ)) (JU (w z) (mfderiv IC IG w z (1 : ℂ))) ≤ C' * Q at h
    let a0 := mfderiv IR I v (L z) (1,0)
    have hVert : (Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderiv IC IG w z (1 : ℂ))).2 = a0 := by
      exact congrArg Prod.snd hd
    have hHoriz : (Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderiv IC IG w z (1 : ℂ))).1 = (1,0) := by
      exact congrArg Prod.fst hd
    have hQ :
        let q := Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderiv IC IG w z (1 : ℂ))
        (q.1.1 ^ 2 + q.1.2 ^ 2) + form.eval₂ (w z : R2 × M).2 q.2
          (D.complexStructure.tangentEndomorphism (w z : R2 × M) q.2) =
          1 + localContinuationDensity D v (L z) := by
      dsimp only
      rw [hHoriz,hVert]
      simp only [one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      rw [localContinuationDensity,hEq _ hz]
      -- The displayed tangent-space functions read literally in the product model.
      congr 1
      exact (congrArg (fun y : R2 × M ↦ form.eval₂ y.2 (a0 : E)
        (D.complexStructure.tangentEndomorphism y (a0 : E))) (hRead z hz))
    dsimp only at hQ h
    rw [hQ] at h
    rw [boundaryAreaDensity,mfderivWithin_univ,hCR z hz]
    exact h
  have hTc : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
  have hGInt : IntegrableOn (boundaryAreaDensity ΩU w univ) T := by
    refine ContinuousOn.integrableOn_compact hTc ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity ΩU hO.uniqueDiffOn
      (hw.of_le (by norm_num))).mono hWide).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hO.mem_nhds (hWide hz))]
  have hIntBoth (Y : Set ℂ) (hY : MeasurableSet Y) (hYT : Y ⊆ T) :
      let N := volume.real Y + ∫ z in Y, localContinuationDensity D v (L z)
      let G := ∫ z in Y, boundaryAreaDensity ΩU w univ z
      N ≤ C*G ∧ G ≤ C'*N := by
    have hOne : IntegrableOn (fun z : ℂ ↦ (1:ℝ)) Y :=
      (integrableOn_const (C := (1 : ℝ)) (μ:=volume) hTc.measure_ne_top : IntegrableOn (fun z : ℂ ↦ (1:ℝ)) T).mono_set hYT
    have hPhys : IntegrableOn (fun z ↦ localContinuationDensity D v (L z)) Y := hInt.mono_set hYT
    have hGraph := hGInt.mono_set hYT
    have hMix := hOne.add hPhys
    have h1 := setIntegral_mono_on hMix (hGraph.const_mul C) hY (fun z hz ↦ (hBoth z (hWide (hYT hz))).1)
    have h2 := setIntegral_mono_on hGraph (hMix.const_mul C') hY (fun z hz ↦ (hBoth z (hWide (hYT hz))).2)
    rw [integral_const_mul] at h1 h2
    change (∫ z in Y, 1 + localContinuationDensity D v (L z)) ≤
      C * ∫ z in Y, boundaryAreaDensity ΩU w univ z at h1
    change (∫ z in Y, boundaryAreaDensity ΩU w univ z) ≤
      C' * ∫ z in Y, 1 + localContinuationDensity D v (L z) at h2
    rw [integral_add hOne hPhys,setIntegral_const,smul_eq_mul,mul_one] at h1 h2
    exact ⟨h1,h2⟩
  have hST : S ⊆ T := fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hAnchorU : dist (eU (w (c+(b : ℂ)))) (eU base) < η := by
    have hz : c+(b : ℂ) ∈ S := by
      change a ≤ ‖c+(b : ℂ)-c‖ ∧ ‖c+(b : ℂ)-c‖ ≤ b
      simp [abs_of_nonneg (ha.le.trans hab),hab]
    change dist (e (w (c+(b : ℂ)) : R2 × M)) (e (s,p)) < η
    rwa [hRead _ (hWide (hST hz))]
  rcases hAlternative hO hw hCR hKmap ha hab hWide hAnchorU with hSmall|⟨z,hz,hCharge⟩
  · exact Or.inl ((hIntBoth S (isCompact_setOf_le_norm_sub_le c a b).measurableSet hST).1.trans_lt
      (by simpa only [mul_comm C] using (lt_div_iff₀ hC).1 hSmall))
  · have hBall : ball z (‖z-c‖/4) ⊆ T := by
      intro x hx
      have hxz : ‖x-z‖ ≤ ‖z-c‖/4 := le_of_lt (by simpa only [mem_ball,dist_eq_norm] using hx)
      have hlo := norm_sub_le_norm_sub_add_norm_sub z x c
      have hhi := norm_sub_le_norm_sub_add_norm_sub x z c
      rw [norm_sub_rev z x] at hlo
      change a/2 ≤ ‖x-c‖ ∧ ‖x-c‖ ≤ 2*b
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    refine Or.inr ⟨z,hz,(div_le_iff₀ hC').2 ?_⟩
    exact hCharge.trans ((hIntBoth _ measurableSet_ball hBall).2.trans_eq (mul_comm _ _))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_residual_small_or_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_residual_small_or_charged
