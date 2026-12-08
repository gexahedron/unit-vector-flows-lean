module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Native.BlockF2TraceBound

/-! A first-jet bound for the same certified ambient frame supplied to a
native chart. The input certificates are for its already selected rotation
products. Only the actual ambient center first jet is needed from the
finite-neck inverse-gauge map; no new transport or frame is selected. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))
local notation "mid" => stripTransportMidpoint
local notation "S" => Floer.closedStrip

private theorem sameCertifiedSphereMatrix_firstJetBound
    (u : C(Square, UnitSphere)) (T : SphereStripTransport u)
    (hCert : SphereStripCertifiedTails u T.matrix)
    (hu : ContDiffOn ℝ ∞ (raw ∘ stripMap u) S)
    {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ S, ‖fderivWithin ℝ (raw ∘ stripMap u) S z‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (stripMap (continuationRetainedCertFrameSphere u T).matrix) S z‖ ≤ C := by
  obtain ⟨C, hC, hMat⟩ := hCert.exists_globalFirstJetBound hu T.smooth hB₀ hB
  exact exists_nativeContinuation_comp_firstJetBound T.matrix
    (continuationRetainedReadRotation (u (mid, mid)))
    (contDiff_continuationRetainedReadRotation _) T.smooth hC hMat

variable {D : Type} [Fintype D]

private theorem sameCertifiedSphereProductMatrix_firstJetBound
    (u : C(Square, D → UnitSphere)) (T : StripProductTransport u)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate u d) (T.coords d).matrix)
    (hRaw : ∀ d, ContDiffOn ℝ ∞ (raw ∘ stripMap (stripSphereCoordinate u d)) S ∧
      ∃ B ≥ (0 : ℝ), ∀ z ∈ S,
        ‖fderivWithin ℝ (raw ∘ stripMap (stripSphereCoordinate u d)) S z‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (stripMap (continuationRetainedCertFrameSphereProduct u T).matrix) S z‖ ≤ C := by
  have hMat (d : D) : ∃ C ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (stripMap (T.coords d).matrix) S z‖ ≤ C := by
    obtain ⟨hu, B, hB₀, hB⟩ := hRaw d
    exact (hCert d).exists_globalFirstJetBound hu (T.coords d).smooth hB₀ hB
  choose C hC hCd using hMat
  let L (z : Point) (d : D) := fderivWithin ℝ (stripMap (T.coords d).matrix) S z
  let sumC := ∑ d, C d
  have hSum : 0 ≤ sumC := Finset.sum_nonneg fun d _ ↦ hC d
  have hProduct (z : Point) (hz : z ∈ S) :
      ‖fderivWithin ℝ (stripMap T.matrixMap) S z‖ ≤ sumC := by
    have hp : HasFDerivWithinAt (stripMap T.matrixMap)
        (ContinuousLinearMap.pi (L z)) S z := by
      apply hasFDerivWithinAt_pi.2
      intro d
      exact ((((T.coords d).smooth.differentiableOn (by simp)) z hz).hasFDerivWithinAt)
    rw [hp.fderivWithin (uniqueDiffOn_closedStrip z hz)]
    apply ContinuousLinearMap.opNorm_le_bound _ hSum
    intro w
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hSum (norm_nonneg _))]
    intro d
    have hd := Finset.single_le_sum (f := C) (fun d _ ↦ hC d) (Finset.mem_univ d)
    exact ((L z d).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((hCd d z hz).trans hd) (norm_nonneg _))
  exact exists_nativeContinuation_comp_firstJetBound T.matrixMap
    (continuationRetainedReadProductRotation (u (mid, mid)))
    (contDiff_continuationRetainedReadProductRotation _) T.matrixMap_smooth hSum hProduct

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- Bound the exact supplied frame matrix from its supplied certified
rotation factors and actual included center budget. The hypothesis is an
equality of the whole ambient matrix, not merely equality of its range or
agreement of end planes. For a finite-neck chart the included center and
its first-jet bound are the literal inverse-gauge ones. -/
theorem exists_sameCertifiedFrame_matrix_firstJetBound
    (v : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (hv : ContDiffOn ℝ ∞ (incl ∘ stripMap v) S)
    {Bv : ℝ} (hBv₀ : 0 ≤ Bv)
    (hBv : ∀ z ∈ S, ‖fderivWithin ℝ (incl ∘ stripMap v) S z‖ ≤ Bv) :
    let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
    let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
    let vD : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
      SphereStripCertifiedTails v₀ T₀.matrix → SphereStripCertifiedTails v₁ T₁.matrix →
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate vD d) (Td.coords d).matrix) →
      (∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
        (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
          ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
        ((continuationRetainedCertFrameSphereProduct vD Td).matrix q)) →
      ∃ BF ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (stripMap F.matrix) S z‖ ≤ BF := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMatrix
  let p : C(Square, A) := ⟨incl ∘ v, (incl).contMDiff.continuous.comp v.continuous⟩
  have hVal (x : Target) : incl x =
      ((x.1.1, ((x.1.2.1 : Vec3), (x.1.2.2 : Vec3))), fun d ↦ (x.2 d : Vec3)) := by
    simp only [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_prodAmbient_apply,
      SmoothEmbedding.coe_id, id_eq, continuationRetained_sphereInclusion_coe,
      cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    exact Prod.ext rfl (funext fun _ ↦ rfl)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let P₀ (x : A) : R³ := ofLp x.1.2.1
  let P₁ (x : A) : R³ := ofLp x.1.2.2
  let Pd (d : D) (x : A) : R³ := ofLp (x.2 d)
  have hP₀ : ContDiff ℝ ∞ P₀ :=
    L.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hP₁ : ContDiff ℝ ∞ P₁ :=
    L.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hPd (d : D) : ContDiff ℝ ∞ (Pd d) :=
    L.contDiff.comp ((contDiff_apply ℝ (fun _ : D ↦ Vec3) d).comp contDiff_snd)
  have hRaw (P : A → R³) (hP : ContDiff ℝ ∞ P) (a : C(Square, UnitSphere))
      (hRead : P ∘ stripMap p = raw ∘ stripMap a) :
      ContDiffOn ℝ ∞ (raw ∘ stripMap a) S ∧
        ∃ B ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (raw ∘ stripMap a) S z‖ ≤ B := by
    rw [← hRead]
    exact ⟨hP.comp_contDiffOn hv, exists_nativeContinuation_comp_firstJetBound p P hP hv hBv₀ hBv⟩
  have h₀ : P₀ ∘ stripMap p = raw ∘ stripMap v₀ := by
    funext z
    change ofLp ((incl (stripMap v z)).1.2.1) = ofLp ((stripMap v z).1.2.1 : Vec3)
    rw [hVal]
  have h₁ : P₁ ∘ stripMap p = raw ∘ stripMap v₁ := by
    funext z
    change ofLp ((incl (stripMap v z)).1.2.2) = ofLp ((stripMap v z).1.2.2 : Vec3)
    rw [hVal]
  have hd (d : D) : Pd d ∘ stripMap p = raw ∘ stripMap (stripSphereCoordinate vD d) := by
    funext z
    change ofLp ((incl (stripMap v z)).2 d) = ofLp ((stripMap v z).2 d : Vec3)
    rw [hVal]
  obtain ⟨hv₀, B₀, hB₀, hb₀⟩ := hRaw P₀ hP₀ v₀ h₀
  obtain ⟨hv₁, B₁, hB₁, hb₁⟩ := hRaw P₁ hP₁ v₁ h₁
  obtain ⟨C₀, hC₀, hf₀⟩ := sameCertifiedSphereMatrix_firstJetBound v₀ T₀ hT₀ hv₀ hB₀ hb₀
  obtain ⟨C₁, hC₁, hf₁⟩ := sameCertifiedSphereMatrix_firstJetBound v₁ T₁ hT₁ hv₁ hB₁ hb₁
  obtain ⟨Cd, hCd, hfd⟩ := sameCertifiedSphereProductMatrix_firstJetBound vD Td hTd
    (fun d ↦ hRaw (Pd d) (hPd d) (stripSphereCoordinate vD d) (hd d))
  let F₀ := continuationRetainedCertFrameSphere v₀ T₀
  let F₁ := continuationRetainedCertFrameSphere v₁ T₁
  let Fd := continuationRetainedCertFrameSphereProduct vD Td
  let vP : C(Square, ℂ) := ⟨fun q ↦ (v q).1.1, v.continuous.fst.fst⟩
  let Fc := cobordismFixedBoundary_complexFrame vP
  have hFc (z : Point) (_ : z ∈ S) : ‖fderivWithin ℝ (stripMap Fc.matrix) S z‖ ≤ 0 := by
    change ‖fderivWithin ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ ℂ) S z‖ ≤ 0
    rw [fderivWithin_const_apply]
    exact le_of_eq ContinuousLinearMap.opNorm_zero
  obtain ⟨C₂, hC₂, hf₂⟩ := F₀.prodMap_firstJetBound F₁ hC₀ hC₁ hf₀ hf₁
  obtain ⟨C₃, hC₃, hf₃⟩ := Fc.prodMap_firstJetBound (F₀.prodMap F₁) le_rfl hC₂ hFc hf₂
  have hSame : F.matrix = ((Fc.prodMap (F₀.prodMap F₁)).prodMap Fd).matrix := by
    apply ContinuousMap.ext
    intro q
    exact hMatrix q
  rw [hSame]
  exact (Fc.prodMap (F₀.prodMap F₁)).prodMap_firstJetBound Fd hC₃ hCd hf₃ hfd

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_sameCertifiedFrame_matrix_firstJetBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sameCertifiedFrame_matrix_firstJetBound

end JainFirst.Unconditional.ContinuationActualIndex
