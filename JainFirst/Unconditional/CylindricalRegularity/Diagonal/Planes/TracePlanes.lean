module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingTraceFactor
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Package S3 (planes): the trace planes of the certified product frame

Agent `ds3`, 5 Dec 2026. Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_PROOF.md`; plan:
`research/agents/cyl_end_data/diagonal/survey/PLAN.md` §3 step 5.

For a map `u` of the strip into the edge-first target whose planar coordinate is constant at the crossing
`c = cobordismFixedPlanarParam σ y₀` (the fibre insertion of a compact map), the literal lower graph brane
`cobordismFixedBoundaryLowerEmbedding hσ k₀` with slope `m = σ'(y₀)`, an upper Lagrangian brane `j₁` over the crossing
(`UpperOverCrossing`), and a certified product frame `F = id ⊕ K`:

* `productFrame_tracePlanes_mem_iff`: the trace planes of `F` (`cobordismFixedBoundaryTracePlanes`) are, side by side
  and at every longitudinal parameter, the planar slope lines `incomingPlanarSlopePlanes m` (the line `ℝ(1 + i m)` on the
  lower side, the horizontal line `ℝ` on the upper side) times the trace planes of `K` for the compact branes `k₀, k₁`
  on the compact centre.

The lower side differentiates the literal graph embedding (`cobordismFixedBoundary_lowerTracePlane_slope`); the upper
side identifies the tangent of `j₁` with that of the horizontal cylinder through `c` times `k₁` it contains
(`tangent_range_eq_of_local_range`, both Lagrangian, as in `horizontalEnd_tangent_eq_upper`). The boundary witnesses of
the compact centre (`compactCentre_start_mem_range`, `compactCentre_finish_mem_range`) are proved from the same data.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes

open JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## The differential of the reassociation -/

section Reassociation

variable {E₀ E₁ E₂ H₀ H₁ H₂ X₀ X₁ X₂ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace X₀] [ChartedSpace H₀ X₀] [IsManifold I₀ ∞ X₀]
  [TopologicalSpace X₁] [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  [TopologicalSpace X₂] [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]

/-- The differential of the inverse reassociation `(x, (y, z)) ↦ ((x, y), z)` is the reassociation of tangent vectors. -/
theorem prodAssocOfModels_symm_mfderivEquiv_apply (p : X₀ × (X₁ × X₂))
    (w : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    (Diffeomorph.prodAssocOfModels I₀ I₁ I₂ X₀ X₁ X₂ ∞).symm.mfderivToContinuousLinearEquiv (by simp) p w =
      ((w.1, w.2.1), w.2.2) := by
  let A := (Diffeomorph.prodAssocOfModels I₀ I₁ I₂ X₀ X₁ X₂ ∞).symm
  have hc : A.mfderivToContinuousLinearEquiv (by simp) p w =
      mfderiv (I₀.prod (I₁.prod I₂)) ((I₀.prod I₁).prod I₂) A p w :=
    DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe A (by simp)) w
  rw [hc]
  have hA : (A : X₀ × (X₁ × X₂) → (X₀ × X₁) × X₂) =
      fun z ↦ ((z.1, (Prod.fst ∘ Prod.snd) z), (Prod.snd ∘ Prod.snd) z) :=
    funext fun _ ↦ Diffeomorph.prodAssocOfModels_symm_apply I₀ I₁ I₂ X₀ X₁ X₂ ∞ _
  have h₀ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) I₀ (Prod.fst : X₀ × (X₁ × X₂) → X₀) p :=
    mdifferentiableAt_fst
  have h₂₃ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) (I₁.prod I₂)
      (Prod.snd : X₀ × (X₁ × X₂) → X₁ × X₂) p :=
    mdifferentiableAt_snd
  have h₁' : MDifferentiableAt (I₁.prod I₂) I₁ (Prod.fst : X₁ × X₂ → X₁) p.2 := mdifferentiableAt_fst
  have h₂' : MDifferentiableAt (I₁.prod I₂) I₂ (Prod.snd : X₁ × X₂ → X₂) p.2 := mdifferentiableAt_snd
  have h₁ := h₁'.comp p h₂₃
  have h₂ := h₂'.comp p h₂₃
  erw [hA, mfderiv_prodMk (h₀.prodMk h₁) h₂, ContinuousLinearMap.prod_apply, mfderiv_prodMk h₀ h₁,
    ContinuousLinearMap.prod_apply, mfderiv_comp_apply p h₁' h₂₃, mfderiv_comp_apply p h₂' h₂₃]
  simp only [mfderiv_fst, mfderiv_snd]
  rfl

end Reassociation

/-! ## The trace planes in the product frame -/

section Generic

local instance planesVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance planesSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance planesRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "hσK" => (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rm" => ((ℂ × (R² × R²)) × (D → R²))
local notation "RV" => ((R² × R²) × (D → R²))
local notation "Square" => (ChordInterval × ChordInterval)

variable {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- **The tangent of a graph-type lower embedding in a product frame.** At a point `p` of the domain where the planar
graph has slope `m`, a frame `eF` of the edge-first target of the form `id ⊕ eK` pulls the tangent of
`cobordismFixedBoundaryLowerEmbedding hσ P'` back to the planar line `ℝ(1 + i m)` times the `eK`-pullback of the
tangent of `P'`. -/
theorem lowerEmbedding_frame_mem_iff {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (P' : SmoothEmbedding I₀ IK ∞ N₀ Cpt) (p : ℝ × N₀) {m : ℝ} (hm : HasDerivAt σ m p.1)
    (eF : Rm ≃L[ℝ] TangentSpace IM (cobordismFixedBoundaryLowerEmbedding hσ P' p))
    (eK : RV ≃L[ℝ] TangentSpace IK (P' p.2))
    (hFK : ∀ x : Rm, eF x = ((x.1.1, (eK (x.1.2, x.2)).1), (eK (x.1.2, x.2)).2)) (x : Rm) :
    eF x ∈ (mfderiv (𝓘(ℝ).prod I₀) IM (cobordismFixedBoundaryLowerEmbedding hσ P') p).range ↔
      x.1.1 ∈ incomingPlanarSlopePlanes m false 0 ∧ eK (x.1.2, x.2) ∈ (mfderiv I₀ IK P' p.2).range := by
  have hL := cobordismFixedBoundary_lowerTracePlane_slope hσ P' p hm eK
  dsimp only at hL
  have hw := (SetLike.ext_iff.mp hL) (x.1.1, (x.1.2, x.2))
  rw [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_comap] at hw
  have heq : eF x =
      (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr eK).trans
        ((Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (sphereProductModel D) ℂ
          (UnitSphere × UnitSphere) (D → UnitSphere) ∞).symm.mfderivToContinuousLinearEquiv (by simp)
          (((cobordismFixedPlanarEmbedding hσ).prodMap P') p))) (x.1.1, (x.1.2, x.2)) := by
    rw [hFK, ContinuousLinearEquiv.trans_apply]
    exact (prodAssocOfModels_symm_mfderivEquiv_apply (I₀ := 𝓘(ℝ, ℂ)) (I₁ := (𝓡 2).prod (𝓡 2))
      (I₂ := sphereProductModel D) (X₀ := ℂ) (X₁ := UnitSphere × UnitSphere) (X₂ := D → UnitSphere)
      (((cobordismFixedPlanarEmbedding hσ).prodMap P') p)
      (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr eK) (x.1.1, (x.1.2, x.2)))).symm
  rw [heq]
  exact hw

/-- The compact centre of a map on the literal lower graph brane lies on the compact lower brane. -/
theorem compactCentre_start_mem_range {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt) (u : C(Square, Tgt))
    (h : ∀ s, u (s, chordStart) ∈ range (cobordismFixedBoundaryLowerEmbedding hσ k₀)) (s : ChordInterval) :
    cobordismFixedBoundary_compactCentre D u (s, chordStart) ∈ range k₀ := by
  obtain ⟨p, hp⟩ := h s
  refine ⟨p.2, ?_⟩
  rw [cobordismFixedBoundaryLowerEmbedding_apply] at hp
  change k₀ p.2 = ((u (s, chordStart)).1.2, (u (s, chordStart)).2)
  rw [← hp]

/-- The compact centre of a map over the crossing whose upper side lies on an upper brane over the crossing lies on
the compact upper brane. -/
theorem compactCentre_finish_mem_range (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt)
    (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt) {c : ℂ} (hUpper : UpperOverCrossing D j₁ k₁ c)
    (u : C(Square, Tgt)) (huc : ∀ q, (u q).1.1 = c)
    (h : ∀ s, u (s, chordFinish) ∈ range j₁) (s : ChordInterval) :
    cobordismFixedBoundary_compactCentre D u (s, chordFinish) ∈ range k₁ := by
  apply hUpper.2
  have he : (((c, (cobordismFixedBoundary_compactCentre D u (s, chordFinish)).1),
      (cobordismFixedBoundary_compactCentre D u (s, chordFinish)).2) : Tgt) = u (s, chordFinish) := by
    rw [← huc (s, chordFinish)]
    rfl
  rw [he]
  exact h s

/-- **Package S3, the planes.** For a map `u` over the crossing `c = cobordismFixedPlanarParam σ y₀`, the literal lower
graph brane with slope `m = σ'(y₀)`, a Lagrangian upper brane over the crossing and a frame `F = id ⊕ K`: the trace
planes of `F` are the planar slope lines `incomingPlanarSlopePlanes m` times the trace planes of `K` (compact branes
`k₀`, `k₁`, compact centre), on both sides and at every longitudinal parameter. -/
theorem productFrame_tracePlanes_mem_iff {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ)
    (hm : HasDerivAt σ m y₀)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hK₁ : (hσK).IsLagrangianEmbedding I₂ k₁)
    (hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    (u : C(Square, Tgt)) (huc : ∀ q, (u q).1.1 = cobordismFixedPlanarParam σ y₀)
    (F : CobordismFixedBoundaryAmbientFrame iM u)
    (K : CobordismFixedBoundaryAmbientFrame iK (cobordismFixedBoundary_compactCentre D u))
    (hFK : ∀ q x, F.frame q x = ((x.1.1, (K.frame q (x.1.2, x.2)).1), (K.frame q (x.1.2, x.2)).2))
    (h₀ : ∀ s, u (s, chordStart) ∈ range (cobordismFixedBoundaryLowerEmbedding hσ k₀))
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (hc₀ : ∀ s, cobordismFixedBoundary_compactCentre D u (s, chordStart) ∈ range k₀)
    (hc₁ : ∀ s, cobordismFixedBoundary_compactCentre D u (s, chordFinish) ∈ range k₁)
    (b : Bool) (s : ℝ) (x : Rm) :
    x ∈ cobordismFixedBoundaryTracePlanes (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u F.frame h₀ h₁ b s ↔
      x.1.1 ∈ incomingPlanarSlopePlanes m b s ∧
        ((x.1.2, x.2) : RV) ∈ cobordismFixedBoundaryTracePlanes k₀ k₁ (cobordismFixedBoundary_compactCentre D u)
          K.frame hc₀ hc₁ b s := by
  cases b
  · -- the lower side: the literal graph brane
    simp only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false, Submodule.mem_comap]
    have hp := (h₀ (stripParameter s)).choose_spec
    set p := (h₀ (stripParameter s)).choose with hpdef
    rw [cobordismFixedBoundaryLowerEmbedding_apply] at hp
    have hp1 : p.1 = y₀ := by
      have h' := congrArg (fun z : Tgt ↦ z.1.1.re) hp
      simp only [cobordismFixedPlanarParam_re] at h'
      rw [h', huc]
      simp
    have hk : k₀ p.2 = cobordismFixedBoundary_compactCentre D u (stripParameter s, chordStart) := by
      change k₀ p.2 = ((u (stripParameter s, chordStart)).1.2, (u (stripParameter s, chordStart)).2)
      rw [← hp]
    have hn : (hc₀ (stripParameter s)).choose = p.2 :=
      k₀.isSmoothEmbedding.isEmbedding.injective ((hc₀ (stripParameter s)).choose_spec.trans hk.symm)
    rw [hn]
    have hm' : HasDerivAt σ m p.1 := hp1 ▸ hm
    have hline : incomingPlanarSlopePlanes m false s = incomingPlanarSlopePlanes m false 0 := by
      rw [incomingPlanarSlopePlanes_lower, incomingPlanarSlopePlanes_lower]
    rw [hline]
    exact lowerEmbedding_frame_mem_iff D hσ k₀ p hm' (F.frame (stripParameter s, chordStart))
      (K.frame (stripParameter s, chordStart)) (hFK _) x
  · -- the upper side: the horizontal cylinder through the crossing inside `j₁`
    simp only [cobordismFixedBoundaryTracePlanes, ite_true, Submodule.mem_comap]
    set c := cobordismFixedPlanarParam σ y₀ with hcdef
    have hn := (h₁ (stripParameter s)).choose_spec
    set n := (h₁ (stripParameter s)).choose with hndef
    have hn' := (hc₁ (stripParameter s)).choose_spec
    set n' := (hc₁ (stripParameter s)).choose with hn'def
    let f := cobordismFixedBoundaryLowerEmbedding (contDiff_const (c := c.im)) k₁
    have hLf : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I₂) f :=
      mixedStageCobordismRelativeLowerEmbedding_isLagrangian D contDiff_const k₁ hK₁.isLagrangianMap
    obtain ⟨ε, hε, hseg⟩ := hUpper.1
    let U : TopologicalSpace.Opens (ℝ × N₂) :=
      ⟨{p | p.1 ∈ Ioo (c.re - ε) (c.re + ε)}, isOpen_Ioo.preimage continuous_fst⟩
    have hU : ∀ z : U, f z.val ∈ range j₁ := by
      rintro ⟨⟨r, k⟩, hr⟩
      have h' := hseg r hr k
      rw [cobordismFixedBoundaryLowerEmbedding_apply]
      exact h'
    have hmem : ((c.re, n') : ℝ × N₂) ∈ U := by
      change c.re ∈ Ioo (c.re - ε) (c.re + ε)
      exact ⟨by linarith, by linarith⟩
    have hxy : f (c.re, n') = j₁ n := by
      rw [cobordismFixedBoundaryLowerEmbedding_apply, hn', hn]
      change (((cobordismFixedPlanarParam (fun _ : ℝ ↦ c.im) c.re,
        (u (stripParameter s, chordFinish)).1.2), (u (stripParameter s, chordFinish)).2) : Tgt) =
          u (stripParameter s, chordFinish)
      have hc : cobordismFixedPlanarParam (fun _ : ℝ ↦ c.im) c.re = (u (stripParameter s, chordFinish)).1.1 := by
        rw [huc]
        apply Complex.ext <;> simp
      rw [hc]
    have hr := tangent_range_eq_of_local_range (form_isSymplectic D).isNondegenerate f.contMDiff
      hLf.isLagrangianMap hL₁ U hU ⟨(c.re, n'), hmem⟩ n hxy
    have hline : incomingPlanarSlopePlanes 0 false 0 = incomingPlanarSlopePlanes m true s := by
      rw [incomingPlanarSlopePlanes_lower, incomingPlanarSlopePlanes_upper]
      simp
    have hmain := lowerEmbedding_frame_mem_iff D (contDiff_const (c := c.im)) k₁ (c.re, n')
      (hasDerivAt_const c.re c.im) (F.frame (stripParameter s, chordFinish))
      (K.frame (stripParameter s, chordFinish)) (hFK _) x
    rw [hline] at hmain
    rw [← hr]
    exact hmain

end Generic

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
