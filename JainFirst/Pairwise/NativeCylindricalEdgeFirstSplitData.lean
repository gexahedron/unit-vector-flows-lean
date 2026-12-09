module

public import JainFirst.Pairwise.NativeCylindricalSelectedSplitData
public import JainFirst.Floer.SphereProduct
public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers
public import JainFirst.Pairwise.NativeCylindricalSplitProjection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import all JainFirst.Pairwise.NativeCylindricalSplitData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The constructed shared datum on the literal edge-first ambient

The fixed-boundary analytic consumers use `(ℂ × (S² × S²)) × remaining`,
with the actual `nativeLiftedCollarForm.prod` form.  This file constructs the
coordinate reassociation, proves equality of the whole smooth forms, and
pulls the already constructed compatible shared datum onto that literal
ambient.  No symplectic coordinate-change or desired block/end readback is
assumed.  Every sphere point, including poles, and every remaining factor
is retained.  This does not claim regularity or a count of strips.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalEdgeFirst

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (D : Type) [Fintype D]

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᵣ" => (JainFirst.Floer.sphereProductModel D)
local notation "Iₖ" => (ModelWithCorners.prod Iₚ Iᵣ)
local notation "Iflat" => (ModelWithCorners.prod Iℂ Iₖ)
local notation "Iedge" => (ModelWithCorners.prod (ModelWithCorners.prod Iℂ Iₚ) Iᵣ)
local notation "Eₚ" => (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "Eᵣ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Eedge" => ((ℂ × Eₚ) × Eᵣ)
local notation "Compact" => (Pair × Rest)
local notation "Edge" => (CobordismFixedBoundaryAmbient Rest)

/-- The actual compact sphere form before adjoining the planar factor. -/
abbrev compactForm : SmoothTwoForm Iₖ Compact :=
  (sphereAreaForm.prod sphereAreaForm).prod (JainFirst.Floer.sphereProductForm D)

/-- This is exactly the form in the fixed-boundary cylindrical consumers. -/
abbrev edgeForm : SmoothTwoForm Iedge Edge :=
  nativeLiftedCollarForm.prod (JainFirst.Floer.sphereProductForm D)

/-- Reassociation of the literal plane, selected pair and complete remaining product. -/
def toCompactProduct : Edge ≃ₘ⟮Iedge, Iflat⟯ (ℂ × Compact) :=
  Diffeomorph.prodAssocOfModels Iℂ Iₚ Iᵣ ℂ Pair Rest ∞

@[simp] theorem toCompactProduct_apply (p : Edge) :
    toCompactProduct D p = (p.1.1, (p.1.2, p.2)) := by
  exact Diffeomorph.prodAssocOfModels_apply Iℂ Iₚ Iᵣ ℂ Pair Rest ∞ p

@[simp] theorem toCompactProduct_symm_apply (p : ℂ × Compact) :
    (toCompactProduct D).symm p = ((p.1, p.2.1), p.2.2) := by
  exact Diffeomorph.prodAssocOfModels_symm_apply Iℂ Iₚ Iᵣ ℂ Pair Rest ∞ p

/-- The derivative regroups the actual tangent vectors, with no auxiliary frame. -/
theorem toCompactProduct_derivative (p : Edge) (v : TangentSpace Iedge p) :
    mfderiv Iedge Iflat (toCompactProduct D) p v = (v.1.1, (v.1.2, v.2)) := by
  have hfun : (toCompactProduct D : Edge → ℂ × Compact) =
      (fun q : Edge ↦ (q.1.1, (q.1.2, q.2))) := by
    funext q
    exact toCompactProduct_apply D q
  rw [hfun]
  have h₁ : MDifferentiableAt Iedge Iℂ (fun q : Edge ↦ q.1.1) p :=
    mdifferentiableAt_fst.comp p mdifferentiableAt_fst
  have h₂ : MDifferentiableAt Iedge Iₚ (fun q : Edge ↦ q.1.2) p :=
    mdifferentiableAt_snd.comp p mdifferentiableAt_fst
  have h₃ : MDifferentiableAt Iedge Iᵣ (fun q : Edge ↦ q.2) p :=
    mdifferentiableAt_snd
  have hd₁ : mfderiv Iedge Iℂ (fun q : Edge ↦ q.1.1) p v = v.1.1 := by
    change mfderiv Iedge Iℂ
      ((Prod.fst : ℂ × Pair → ℂ) ∘ (Prod.fst : Edge → ℂ × Pair)) p v = _
    rw [mfderiv_comp_apply (I' := ModelWithCorners.prod Iℂ Iₚ) p
      mdifferentiableAt_fst mdifferentiableAt_fst, mfderiv_fst, mfderiv_fst]
    rfl
  have hd₂ : mfderiv Iedge Iₚ (fun q : Edge ↦ q.1.2) p v = v.1.2 := by
    change mfderiv Iedge Iₚ
      ((Prod.snd : ℂ × Pair → Pair) ∘ (Prod.fst : Edge → ℂ × Pair)) p v = _
    rw [mfderiv_comp_apply (I' := ModelWithCorners.prod Iℂ Iₚ) p
      mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  have hpair :
      (mfderiv Iedge Iℂ (fun q : Edge ↦ q.1.1) p v,
        (mfderiv Iedge Iₚ (fun q : Edge ↦ q.1.2) p v,
          mfderiv Iedge Iᵣ (fun q : Edge ↦ q.2) p v)) =
        (v.1.1, (v.1.2, v.2)) := by
    rw [hd₁, hd₂, mfderiv_snd]
    rfl
  rw [mfderiv_prodMk h₁ (h₂.prodMk h₃), mfderiv_prodMk h₂ h₃]
  convert! (transparency := .all) (postTransparency := .all) hpair using 0

/-- Equality of the actual full smooth forms, not a supplied transport certificate. -/
theorem toCompactProduct_mpullback :
    SmoothForm.mpullback (toCompactProduct D) (toCompactProduct D).contMDiff
      (stdComplexSymplecticForm.constSmooth.prod (compactForm D)) = edgeForm D := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback, toCompactProduct_derivative,
    toCompactProduct_derivative]
  simp only [SmoothTwoForm.eval₂_prod, compactForm, edgeForm,
    nativeLiftedCollarForm, Manifold.tangentSpaceProdEquiv_apply]
  rw [toCompactProduct_apply]
  simp only [add_assoc]

variable {J₀ : SmoothAlmostComplexStructure
    (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
      (JainFirst.Floer.sphereProductModel D))
    ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  (h₀ : (compactForm D).Compatible J₀)
  (Q : Fin 3 → StripData (compactForm D)) (c : ℝ)

/-- The actual pullback of the constructed split structure by the proved reassociation. -/
def edgeStructure (t : ℝ) : SmoothAlmostComplexStructure Iedge Edge :=
  SmoothAlmostComplexStructure.pullback (toCompactProduct D)
    (NativeCylindricalSplit.ambientStructure h₀ Q c t)

theorem structure_smooth :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ) Iedge)
      (ModelWithCorners.prod Iedge 𝓘(ℝ, Eedge →L[ℝ] Eedge)) ∞
      (fun q : ℝ × Edge ↦ TotalSpace.mk' (Eedge →L[ℝ] Eedge)
        (E := fun x : Edge ↦ TangentSpace Iedge x →L[ℝ] TangentSpace Iedge x)
        q.2 ((edgeStructure D h₀ Q c q.1).toEndomorphism q.2)) :=
  SmoothAlmostComplexStructure.contMDiff_pullback_family (toCompactProduct D)
    (NativeCylindricalSplit.ambientStructure_smooth h₀ Q c)

theorem structure_compatible (t : ℝ) :
    (edgeForm D).Compatible (edgeStructure D h₀ Q c t) := by
  have h := (NativeCylindricalSplit.ambientStructure_compatible h₀ Q c t).pullback
    (toCompactProduct D)
  rw [toCompactProduct_mpullback] at h
  exact h

/-- The literal native edge-first family; the planar/compact regrouping is not a premise. -/
def family : ContMDiffAlmostComplexStructureFamily Iedge Edge 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff (fun q ↦ (edgeStructure D h₀ Q c q.1).toEndomorphism q.2)
    (structure_smooth D h₀ Q c)
    (fun q v ↦ (edgeStructure D h₀ Q c q.1).apply_apply q.2 v)

/-- A genuine compatible zero-H datum on the exact native cylindrical form. -/
def data : StripData (edgeForm D) where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := family D h₀ Q c
  tame t p v hv := by
    have hfamily (s : ℝ) (q : Edge) (w : TangentSpace Iedge q) :
        (family D h₀ Q c).tangentEndomorphism (s, q) w =
          (edgeStructure D h₀ Q c s).toEndomorphism q w := by
      unfold family
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
      exact DFunLike.congr_fun
        (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (s, q)) w
    rw [hfamily]
    exact (SmoothTwoForm.tames_iff.mp (structure_compatible D h₀ Q c t).tames) p v hv
  invariant t p v w := by
    have hfamily (s : ℝ) (q : Edge) (w : TangentSpace Iedge q) :
        (family D h₀ Q c).tangentEndomorphism (s, q) w =
          (edgeStructure D h₀ Q c s).toEndomorphism q w := by
      unfold family
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
      exact DFunLike.congr_fun
        (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (s, q)) w
    rw [hfamily, hfamily]
    exact (SmoothTwoForm.invariant_iff.mp (structure_compatible D h₀ Q c t).invariant) p v w

@[simp] theorem data_hamiltonian (t : ℝ) (p : Edge) :
    (data D h₀ Q c).hamiltonian (t, p) = 0 := rfl

/-- The full original tangent endomorphism is the actual split block, in edge-first order. -/
theorem data_block (t : ℝ) (p : Edge) (v : TangentSpace Iedge p) :
    (data D h₀ Q c).complexStructure.tangentEndomorphism (t, p) v =
      ((Complex.I * v.1.1,
          ((NativeCylindricalSplit.compactStructure h₀ Q c (t, p.1.1)).toEndomorphism
            (p.1.2, p.2) (v.1.2, v.2)).1),
        ((NativeCylindricalSplit.compactStructure h₀ Q c (t, p.1.1)).toEndomorphism
          (p.1.2, p.2) (v.1.2, v.2)).2) := by
  change (family D h₀ Q c).tangentEndomorphism (t, p) v = _
  have hfamily : (family D h₀ Q c).tangentEndomorphism (t, p) v =
      (edgeStructure D h₀ Q c t).toEndomorphism p v := by
    unfold family
    rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
    exact DFunLike.congr_fun
      (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (t, p)) v
  rw [hfamily]
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply (toCompactProduct D)
    (NativeCylindricalSplit.ambientStructure h₀ Q c t) p v
  change mfderiv Iedge Iflat (toCompactProduct D) p
      ((edgeStructure D h₀ Q c t).toEndomorphism p v) =
    (NativeCylindricalSplit.ambientStructure h₀ Q c t).toEndomorphism
      (toCompactProduct D p) (mfderiv Iedge Iflat (toCompactProduct D) p v) at h
  rw [toCompactProduct_derivative, toCompactProduct_derivative] at h
  have hb := NativeCylindricalSplit.data_block h₀ Q c t
    (p.1.1, (p.1.2, p.2)) (v.1.1, (v.1.2, v.2))
  change (NativeCylindricalSplit.ambientStructure h₀ Q c t).toEndomorphism
      (p.1.1, (p.1.2, p.2)) (v.1.1, (v.1.2, v.2)) = _ at hb
  rw [toCompactProduct_apply, hb] at h
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (fun q : ℂ × (Eₚ × Eᵣ) ↦ q.1) h
    · exact congrArg (fun q : ℂ × (Eₚ × Eᵣ) ↦ q.2.1) h
  · exact congrArg (fun q : ℂ × (Eₚ × Eᵣ) ↦ q.2.2) h

/-- At every true end plateau, the entire prescribed compact ACS is retained. -/
theorem data_at_end {c : ℝ} (hc : 0 < c) (i : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ nativeCylindricalEndNeighborhood c i)
    (x : Compact) (v : TangentSpace Iedge ((z, x.1), x.2)) :
    (data D h₀ Q c).complexStructure.tangentEndomorphism (t, ((z, x.1), x.2)) v =
      ((Complex.I * v.1.1,
        ((Q i).complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).1),
        ((Q i).complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).2) := by
  have hBlock := data_block D h₀ Q c t ((z, x.1), x.2) v
  have hRead :
      (NativeCylindricalSplit.compactStructure h₀ Q c (t, z)).toEndomorphism x =
        (Q i).complexStructure.tangentEndomorphism (t, x) := by
    rw [NativeCylindricalSplit.compactStructure_at_end h₀ Q hc i t hz,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    ext w
    exact ((Q i).complexStructure.tangentEndomorphism_apply (t, x) w).symm
  have hComponents := congrArg
    (fun w : Eₚ × Eᵣ ↦ ((Complex.I * v.1.1, w.1), w.2))
    (DFunLike.congr_fun hRead (v.1.2, v.2))
  convert! (transparency := .all) (postTransparency := .all)
    (hBlock.trans hComponents) using 0

/-- The same compact lower structure is present at every ambient point, not just crossings. -/
theorem data_at_lower
    (hLower : ∀ i, (Q i).complexStructure.freezeSmooth 0 = J₀)
    (p : Edge) (v : TangentSpace Iedge p) :
    (data D h₀ Q c).complexStructure.tangentEndomorphism (0, p) v =
      ((Complex.I * v.1.1, (J₀.toEndomorphism (p.1.2, p.2) (v.1.2, v.2)).1),
        (J₀.toEndomorphism (p.1.2, p.2) (v.1.2, v.2)).2) := by
  have hBlock := data_block D h₀ Q c 0 p v
  have hRead := congrArg
    (fun J : SmoothAlmostComplexStructure Iₖ Compact ↦ J.toEndomorphism (p.1.2, p.2))
    (NativeCylindricalSplit.compactStructure_at_lower h₀ Q c hLower p.1.1)
  have hComponents := congrArg
    (fun w : Eₚ × Eᵣ ↦ ((Complex.I * v.1.1, w.1), w.2))
    (DFunLike.congr_fun hRead (v.1.2, v.2))
  convert! (transparency := .all) (postTransparency := .all)
    (hBlock.trans hComponents) using 0

/-- The planar block is globally standard on the literal edge-first ambient. -/
theorem data_planar_block (t : ℝ) (p : Edge) (v : TangentSpace Iedge p) :
    ((data D h₀ Q c).complexStructure.tangentEndomorphism (t, p) v).1.1 =
      Complex.I * v.1.1 := by rw [data_block]

/-- The Hamiltonian field on the actual native form vanishes, not just its planar part. -/
theorem data_hamiltonianVectorField (t : ℝ) (p : Edge) :
    (edgeForm D).hamiltonianVectorField
      (fun x ↦ (data D h₀ Q c).hamiltonian (t, x)) p = 0 := by
  change (edgeForm D).hamiltonianVectorField (fun _ ↦ (0 : ℝ)) p = 0
  rw [SmoothTwoForm.hamiltonianVectorField_const]
  rfl


/-- The selected native crossing lies in its whole end plateau, so the exact
original compact Hamiltonian and ACS are retained on the full compact fibre. -/
theorem data_at_selected_end {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR)
    (hZero : ∀ i t x, (Q i).hamiltonian (t, x) = 0)
    (i : Fin 3) (t : ℝ) (x : Compact)
    (v : TangentSpace Iedge ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) :
    let c := R * horizontalTraceRotation.im
    let A := data D h₀ Q c
    A.hamiltonian (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) =
        (Q i).hamiltonian (t, x) ∧
      A.complexStructure.tangentEndomorphism
        (t, ((nativeCylindricalSelectedEndPoint W i, x.1), x.2)) v =
        ((Complex.I * v.1.1,
          ((Q i).complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).1),
          ((Q i).complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).2) := by
  refine ⟨?_, ?_⟩
  · rw [data_hamiltonian, hZero]
  · exact data_at_end D h₀ Q (nativeCylindricalEndScale_pos hR) i t
      (nativeCylindricalSelectedEndPoint_mem_neighborhood W i) x v

/-- The exact same datum has its common lower structure along both complete
selected graphs and every real parameter of their affine moving family. -/
theorem data_at_moving_lower {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR)
    (hLower : ∀ i, (Q i).complexStructure.freezeSmooth 0 = J₀)
    (r x : ℝ) (m : Compact)
    (v : TangentSpace Iedge
      ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) :
    let A := data D h₀ Q (R * horizontalTraceRotation.im)
    A.complexStructure.tangentEndomorphism
      (0, ((cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m.1), m.2)) v =
      ((Complex.I * v.1.1, (J₀.toEndomorphism m (v.1.2, v.2)).1),
        (J₀.toEndomorphism m (v.1.2, v.2)).2) :=
  data_at_lower D h₀ Q _ hLower _ v

/-- This is literally the planar readout in the fixed-boundary analytic consumers. -/
def planarProjection : C^∞⟮Iedge, Edge; Iℂ, ℂ⟯ :=
  ⟨fun p ↦ p.1.1, contMDiff_fst.comp contMDiff_fst⟩

theorem planarProjection_mvfderiv (p : Edge) (v : TangentSpace Iedge p) :
    mvfderiv Iedge (planarProjection D) p v = v.1.1 := by
  change mvfderiv Iedge ((((id : ℂ → ℂ) ∘ Prod.fst) ∘ Prod.fst)) p v = _
  rw [mvfderiv_comp_fst_apply, mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv, fderiv_id]
  rfl

theorem data_projection_J (t : ℝ) (p : Edge) (v : TangentSpace Iedge p) :
    mvfderiv Iedge (planarProjection D) p
      ((data D h₀ Q c).complexStructure.tangentEndomorphism (t, p) v) =
      Complex.I * mvfderiv Iedge (planarProjection D) p v := by
  rw [planarProjection_mvfderiv, data_planar_block, planarProjection_mvfderiv]

theorem data_projection_H (t : ℝ) (p : Edge) :
    mvfderiv Iedge (planarProjection D) p
      ((edgeForm D).hamiltonianVectorField
        (fun x ↦ (data D h₀ Q c).hamiltonian (t, x)) p) = 0 := by
  rw [data_hamiltonianVectorField, map_zero]

/-- Projection holomorphicity follows from the actual original native PDE
on the exact edge-first form; it is not a constructor assumption. -/
theorem projected_strip_analyticAt {L₀ L₁ : Set Edge}
    {input output : HamiltonianChord (data D h₀ Q c) L₀ L₁}
    (u : Strip (data D h₀ Q c) input output) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (NativePlanarBarrier.complexStripMap
      (NativePlanarProjection.projectedMap (planarProjection D) u)) z := by
  apply NativePlanarProjection.projectedMap_analyticAt
    (planarProjection D) u isOpen_univ
    (fun t p _ v ↦ data_projection_J D h₀ Q c t p v)
    (fun t p _ ↦ data_projection_H D h₀ Q c t p) hz
  exact mem_univ _

end JainFirst.Pairwise.NativeCylindricalEdgeFirst
