module

public import JainFirst.Pairwise.NativeCylindricalEndAmbientMap
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
public import JainFirst.Pairwise.ClockedSquareCoefficientGauge
public import JainFirst.Floer.SignedSquareClassCore
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Outgoing compact boundary transport on the original selected data

The relevant map at time `t` is the original native edge isotopy followed by
the final-frame flow of the *one held cylindrical datum*. This endpoint leaf
does not compare two independently finalized lower branes or choose a new
ordinary or cylindrical datum.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Analysis Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {E : Type} [Fintype E] [DecidableEq E]
local notation "X" => (Dart E → UnitSphere)
local notation "Form" => sphereProductForm (Dart E)

variable (C : StripData Form) {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)

/-- The same cylindrical final-frame gauge at every time, applied after the
original native selected-edge isotopy. -/
def outgoingCompactBoundaryTransport (t : unitInterval) (x : X) : X :=
  chordFlow C (t : ℝ) 1 (nativeTraceEdgeEndHomotopy hR hsmall e (t, x))

@[simp] theorem outgoingCompactBoundaryTransport_zero (x : X) :
    outgoingCompactBoundaryTransport C hR hsmall e 0 x = chordFlow C 0 1 x := by
  simp [outgoingCompactBoundaryTransport]

@[simp] theorem outgoingCompactBoundaryTransport_one (x : X) :
    outgoingCompactBoundaryTransport C hR hsmall e 1 x =
      nativeTraceEdgeEndHomeomorph hR hsmall e x := by
  simp [outgoingCompactBoundaryTransport, chordFlow_self]

theorem continuous_outgoingCompactBoundaryTransport :
    Continuous (fun p : unitInterval × X ↦
      outgoingCompactBoundaryTransport C hR hsmall e p.1 p.2) := by
  let hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have ht : Continuous (fun p : unitInterval × X ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun p : unitInterval × X ↦
      nativeTraceEdgeEndHomotopy hR hsmall e p) :=
    (nativeTraceEdgeEndHomotopy hR hsmall e).continuous
  exact (chordFlow_contMDiff C hσ).continuous.comp
    ((ht.prodMk (continuous_const : Continuous fun _ : unitInterval × X ↦ (1 : ℝ))).prodMk hp)

/-- The full path is retained pointwise, including the original time
parameter. No assertion that it is a chord of an independently chosen
Hamiltonian follows from this definition. -/
def outgoingCompactBoundaryPath (x : C(unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t ↦ outgoingCompactBoundaryTransport C hR hsmall e t (x t),
    (continuous_outgoingCompactBoundaryTransport C hR hsmall e).comp
      (continuous_id.prodMk x.continuous)⟩

@[simp] theorem outgoingCompactBoundaryPath_apply (x : C(unitInterval, X))
    (t : unitInterval) :
    outgoingCompactBoundaryPath C hR hsmall e x t =
      outgoingCompactBoundaryTransport C hR hsmall e t (x t) := rfl

/-- The exact lower support is the final-frame image under this cylindrical
datum, and the exact upper support is the native outgoing trace brane.
This is an ordered equality on the full dart product. -/
theorem outgoingCompactBoundaryTransport_ordered_support
    (Γ : Set X) (s : Finset E) :
    (outgoingCompactBoundaryTransport C hR hsmall e 0 '' Γ,
      outgoingCompactBoundaryTransport C hR hsmall e 1 '' edgeStage (insert e s)) =
      (chordFinalLower C Γ,
        (nativeTraceEndStageBrane hR hsmall e (insert e s, true)).support) := by
  apply Prod.ext
  · change outgoingCompactBoundaryTransport C hR hsmall e 0 '' Γ =
      chordFlow C 0 1 '' Γ
    rw [show outgoingCompactBoundaryTransport C hR hsmall e 0 = chordFlow C 0 1
      from funext (outgoingCompactBoundaryTransport_zero C hR hsmall e)]
  · change outgoingCompactBoundaryTransport C hR hsmall e 1 ''
      edgeStage (insert e s) = (nativeTraceEndStageBrane hR hsmall e (insert e s, true)).support
    rw [show outgoingCompactBoundaryTransport C hR hsmall e 1 =
      (nativeTraceEdgeEndHomeomorph hR hsmall e : X → X)
      from funext (outgoingCompactBoundaryTransport_one C hR hsmall e)]
    exact (nativeTraceEdgeEndHomeomorph_image_edgeStage_insert hR hsmall e s).trans
      (nativeTraceEndStageBrane_outgoing_support hR hsmall e s).symm

/-- The compact comparison can store the same Hamiltonian in its seed datum.
The restriction to the lower brane uses literally the same time map; no
identity of the independently chosen almost-complex families is required. -/
theorem outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian
    (A : StripData Form) (hA : C.hamiltonian = A.hamiltonian)
    (Γ : Set X) (s : Finset E) :
    (outgoingCompactBoundaryTransport C hR hsmall e 0 '' Γ,
      outgoingCompactBoundaryTransport C hR hsmall e 1 '' edgeStage (insert e s)) =
      (chordFinalLower A Γ,
        (nativeTraceEndStageBrane hR hsmall e (insert e s, true)).support) := by
  rw [outgoingCompactBoundaryTransport_ordered_support]
  have hf : chordFlow C 0 1 = chordFlow A 0 1 := by
    funext x
    unfold chordFlow chordVectorField
    rw [hA]
  change (chordFlow C 0 1 '' Γ, _) = (chordFlow A 0 1 '' Γ, _)
  rw [hf]

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Update exactly the selected pair, with the original dart product as target. -/
def outgoingPairUpdate (e : E) (f : ℝ × N → N) (t : ℝ) (x : X)
    (d : Dart E) : UnitSphere :=
  if d.1 = e then
    if d.2 then (f (t, nativeEndPairRead e x)).2
    else (f (t, nativeEndPairRead e x)).1
  else x d

@[simp] theorem nativeEndPairRead_outgoingPairUpdate (f : ℝ × N → N)
    (t : ℝ) (x : X) :
    nativeEndPairRead e (outgoingPairUpdate e f t x) = f (t, nativeEndPairRead e x) := by
  simp [nativeEndPairRead, outgoingPairUpdate]

/-- No global geometry of the inactive darts is changed. -/
theorem outgoingPairUpdate_comp
    (f g : ℝ × N → N) (t : ℝ) (x : X)
    (hfg : ∀ p : N, f (t, g (t, p)) = p) :
    outgoingPairUpdate e f t (outgoingPairUpdate e g t x) = x := by
  funext d
  rcases d with ⟨e', b⟩
  by_cases he : e' = e
  · subst e'
    have hPair := hfg (nativeEndPairRead e x)
    cases b
    · simpa only [outgoingPairUpdate, nativeEndPairRead_outgoingPairUpdate,
        ite_true, Bool.false_eq_true, ite_false] using congrArg Prod.fst hPair
    · simpa only [outgoingPairUpdate, nativeEndPairRead_outgoingPairUpdate,
        ite_true] using congrArg Prod.snd hPair
  · simp [outgoingPairUpdate, he]

theorem contMDiff_outgoingPairUpdate (f : ℝ × N → N)
    (hf : ContMDiff (𝓘(ℝ).prod I₂) I₂ ∞ f) :
    ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞
      (fun p : ℝ × X ↦ outgoingPairUpdate e f p.1 p.2) := by
  have hPair : ContMDiff (𝓘(ℝ).prod Iₛ) I₂ ∞
      (fun p : ℝ × X ↦ f (p.1, nativeEndPairRead e p.2)) :=
    hf.comp (contMDiff_fst.prodMk ((contMDiff_nativeEndPairRead e).comp contMDiff_snd))
  apply contMDiff_pi_iff.2
  intro d
  by_cases hd : d.1 = e
  · cases hb : d.2
    · simpa only [outgoingPairUpdate, ite_eq_left hd, hb,
        Bool.false_eq_true, ite_false] using hPair.fst
    · simpa only [outgoingPairUpdate, ite_eq_left hd, hb, ite_true] using hPair.snd
  · simpa only [outgoingPairUpdate, ite_eq_right hd] using
      ((contMDiff_apply : ContMDiff Iₛ (𝓡 2) ∞ (fun x : X ↦ x d)).comp contMDiff_snd)

/-- Unclamped smooth extension of the actual two-sphere edge homotopy. -/
def outgoingPairRaw (p : ℝ × N) : N :=
  let D := nativeTraceSphereEndData hR hsmall
  nativeSphereEndShearFlow D.angularParameter D.scale (-p.1)
    (nativeSphereEndRotationFlow D p.1 p.2)

/-- Undo the shear first and then the rotation, on the same two spheres. -/
def outgoingPairRawInv (p : ℝ × N) : N :=
  let D := nativeTraceSphereEndData hR hsmall
  nativeSphereEndRotationFlow D (-p.1)
    (nativeSphereEndShearFlow D.angularParameter D.scale p.1 p.2)

theorem contMDiff_outgoingPairRaw :
    ContMDiff (𝓘(ℝ).prod I₂) I₂ ∞ (outgoingPairRaw hR hsmall) := by
  let D := nativeTraceSphereEndData hR hsmall
  have hS := contMDiff_edgeHamiltonianFlow
    (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale)
  have hR' := contMDiff_edgeHamiltonianFlow
    (contMDiff_nativeSphereEndRotationHamiltonian D)
  exact hS.comp (contMDiff_fst.neg.prodMk hR')

theorem contMDiff_outgoingPairRawInv :
    ContMDiff (𝓘(ℝ).prod I₂) I₂ ∞ (outgoingPairRawInv hR hsmall) := by
  let D := nativeTraceSphereEndData hR hsmall
  have hS := contMDiff_edgeHamiltonianFlow
    (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale)
  have hR' := contMDiff_edgeHamiltonianFlow
    (contMDiff_nativeSphereEndRotationHamiltonian D)
  exact hR'.comp (contMDiff_fst.neg.prodMk hS)

theorem outgoingPairRawInv_raw (t : ℝ) (p : N) :
    outgoingPairRawInv hR hsmall (t, outgoingPairRaw hR hsmall (t, p)) = p := by
  let D := nativeTraceSphereEndData hR hsmall
  unfold outgoingPairRawInv outgoingPairRaw nativeSphereEndRotationFlow nativeSphereEndShearFlow
  dsimp only
  rw [edgeHamiltonianFlow_flow_neg
        (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale),
      edgeHamiltonianFlow_neg_flow (contMDiff_nativeSphereEndRotationHamiltonian D)]

theorem outgoingPairRaw_rawInv (t : ℝ) (p : N) :
    outgoingPairRaw hR hsmall (t, outgoingPairRawInv hR hsmall (t, p)) = p := by
  let D := nativeTraceSphereEndData hR hsmall
  unfold outgoingPairRawInv outgoingPairRaw nativeSphereEndRotationFlow nativeSphereEndShearFlow
  dsimp only
  rw [edgeHamiltonianFlow_flow_neg (contMDiff_nativeSphereEndRotationHamiltonian D),
      edgeHamiltonianFlow_neg_flow
        (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale)]

theorem outgoingPairUpdate_raw_eq_native (t : unitInterval) (x : X) :
    outgoingPairUpdate e (outgoingPairRaw hR hsmall) (t : ℝ) x =
      nativeTraceEdgeEndHomotopy hR hsmall e (t, x) := rfl

/-- Smooth extension of the actual boundary-pair transformation. -/
def outgoingCompactBoundaryRaw (p : ℝ × X) : X :=
  chordFlow C p.1 1 (outgoingPairUpdate e (outgoingPairRaw hR hsmall) p.1 p.2)

/-- The true time-slice inverse, using the same cylindrical datum. -/
def outgoingCompactBoundaryRawInv (p : ℝ × X) : X :=
  outgoingPairUpdate e (outgoingPairRawInv hR hsmall) p.1 (chordFlow C 1 p.1 p.2)

theorem outgoingCompactBoundaryRaw_eq (t : unitInterval) (x : X) :
    outgoingCompactBoundaryRaw C hR hsmall e ((t : ℝ), x) =
      outgoingCompactBoundaryTransport C hR hsmall e t x := rfl

theorem contMDiff_outgoingCompactBoundaryRaw :
    ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞ (outgoingCompactBoundaryRaw C hR hsmall e) := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  exact (chordFlow_contMDiff C hσ).comp
    ((contMDiff_fst.prodMk contMDiff_const).prodMk
      (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)))

theorem contMDiff_outgoingCompactBoundaryRawInv :
    ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞
      (outgoingCompactBoundaryRawInv C hR hsmall e) := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  exact (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRawInv hR hsmall)).comp
    (contMDiff_fst.prodMk ((chordFlow_contMDiff C hσ).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)))

theorem outgoingCompactBoundaryRawInv_raw (t : ℝ) (x : X) :
    outgoingCompactBoundaryRawInv C hR hsmall e
      (t, outgoingCompactBoundaryRaw C hR hsmall e (t, x)) = x := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  simp only [outgoingCompactBoundaryRawInv, outgoingCompactBoundaryRaw,
    chordFlow_trans C hσ, chordFlow_self]
  exact outgoingPairUpdate_comp e _ _ t x (outgoingPairRawInv_raw hR hsmall t)

theorem outgoingCompactBoundaryRaw_rawInv (t : ℝ) (x : X) :
    outgoingCompactBoundaryRaw C hR hsmall e
      (t, outgoingCompactBoundaryRawInv C hR hsmall e (t, x)) = x := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  simp only [outgoingCompactBoundaryRaw, outgoingCompactBoundaryRawInv]
  rw [outgoingPairUpdate_comp e _ _ t _ (outgoingPairRaw_rawInv hR hsmall t),
    chordFlow_trans C hσ, chordFlow_self]

local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- Exact signed-clock derivative of an autonomous Hamiltonian flow acting
on a varying point. The signed field is derived from the complete real flow,
not from a formal time support identity. -/
theorem mfderiv_signedEdgeFlow_comp (H : N → ℝ)
    (hH : ContMDiff I₂ 𝓘(ℝ) ∞ H) (c t : ℝ) (v : ℝ → N)
    (hv : MDifferentiableAt 𝓘(ℝ) I₂ v t) :
    mfderiv 𝓘(ℝ) I₂
        (fun u : ℝ ↦ edgeHamiltonianFlow H (u * c) (v u)) t (1 : ℝ) =
      mfderiv I₂ I₂ (edgeHamiltonianFlow H (t * c)) (v t)
        (mfderiv 𝓘(ℝ) I₂ v t (1 : ℝ)) +
      c • edgeHamiltonianField H (edgeHamiltonianFlow H (t * c) (v t)) := by
  have hV : ContMDiff I₂ I₂.tangent 1
      (fun x : N ↦ (⟨x, edgeHamiltonianField H x⟩ : TangentBundle I₂ N)) :=
    (contMDiff_edgeHamiltonianField hH).of_le (by simp)
  let W := fun (_ : ℝ) ↦ c • edgeHamiltonianField H
  have hW : ContMDiff (𝓘(ℝ).prod I₂) I₂.tangent 1
      (fun p : ℝ × N ↦ (⟨p.2, W p.1 p.2⟩ : TangentBundle I₂ N)) :=
    (ContMDiff.const_smul_section (a := c) hV).comp contMDiff_snd
  have hComplete : IsCompleteVectorField (timeDependentSuspensionField W) :=
    isCompleteVectorField_timeDependentSuspensionField hW isCompact_univ (by simp)
  have hFlow (u : ℝ) :
      timeDependentFlowOf W 0 u = edgeHamiltonianFlow H (u * c) := by
    simpa only [sub_zero, edgeHamiltonianFlow, W] using
      timeDependentFlowOf_const_smul hV (isComplete_edgeHamiltonianField hH) c 0 u
  have hτ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_id t
  have hd := (hasMFDerivAt_timeDependentFlowOf_comp hComplete hW hτ
    hv.hasMFDerivAt 0).mfderiv
  have h1 := DFunLike.congr_fun hd (1 : ℝ)
  simpa only [id_eq, hFlow, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, one_smul, W, Pi.smul_apply] using h1

/-- The generator of S(-t) after R(t) on the actual selected pair.
The shear Hamiltonian is subtracted, and the rotation Hamiltonian is
evaluated after undoing the shear. -/
def outgoingPairGenerator (p : ℝ × N) : ℝ :=
  let D := nativeTraceSphereEndData hR hsmall
  nativeSphereEndRotationHamiltonian D
      (nativeSphereEndShearFlow D.angularParameter D.scale p.1 p.2) -
    nativeSphereEndShearHamiltonian D.angularParameter D.scale p.2

theorem contMDiff_outgoingPairGenerator :
    ContMDiff (𝓘(ℝ).prod I₂) 𝓘(ℝ) ∞ (outgoingPairGenerator hR hsmall) := by
  let D := nativeTraceSphereEndData hR hsmall
  have hS := contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale
  have hR' := contMDiff_nativeSphereEndRotationHamiltonian D
  exact (hR'.comp (contMDiff_edgeHamiltonianFlow hS)).sub (hS.comp contMDiff_snd)

/-- The exact original two-sphere isotopy solves the equation of the
constructed generator, at every real time before restriction to the strip. -/
theorem outgoingPairRaw_generator (t : ℝ) (p : N) :
    mfderiv 𝓘(ℝ) I₂ (fun u : ℝ ↦ outgoingPairRaw hR hsmall (u, p)) t (1 : ℝ) =
      (σedge).hamiltonianVectorField (fun q ↦ outgoingPairGenerator hR hsmall (t, q))
        (outgoingPairRaw hR hsmall (t, p)) := by
  let D := nativeTraceSphereEndData hR hsmall
  let Hs := nativeSphereEndShearHamiltonian D.angularParameter D.scale
  let Hr := nativeSphereEndRotationHamiltonian D
  have hS : ContMDiff I₂ 𝓘(ℝ) ∞ Hs :=
    contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale
  have hR' : ContMDiff I₂ 𝓘(ℝ) ∞ Hr := contMDiff_nativeSphereEndRotationHamiltonian D
  let v : ℝ → N := fun u ↦ edgeHamiltonianFlow Hr u p
  let F := edgeHamiltonianTimeDiffeomorph Hs hS (-t)
  let hσ := (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  have hvSmooth : ContMDiff 𝓘(ℝ) I₂ ∞ v :=
    (contMDiff_edgeHamiltonianFlow hR').comp (contMDiff_id.prodMk contMDiff_const)
  have hv : MDifferentiableAt 𝓘(ℝ) I₂ v t :=
    hvSmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hv' : mfderiv 𝓘(ℝ) I₂ v t (1 : ℝ) =
      edgeHamiltonianField Hr (v t) := by
    have hcurve := isMIntegralCurve_edgeHamiltonianFlow hR' p t
    change HasMFDerivAt 𝓘(ℝ) I₂ v t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (edgeHamiltonianField Hr (v t))) at hcurve
    have h1 := DFunLike.congr_fun hcurve.mfderiv (1 : ℝ)
    simpa using h1
  have hneg := mfderiv_signedEdgeFlow_comp Hs hS (-1) t v hv
  simp only [mul_neg, mul_one, neg_smul, one_smul, hv'] at hneg
  have hFsurj : Function.Surjective (mfderiv I₂ I₂ F (v t)) := by
    intro w
    exact ⟨mfderiv I₂ I₂ F.symm (F (v t)) w,
      F.mfderiv_apply_mfderiv_symm_apply (by simp) (v t) w⟩
  have hNat := hσ.mfderiv_hamiltonianVectorField_comp hσ F.contMDiff
    (edgeHamiltonianTimeDiffeomorph_mpullback hS (-t)) hFsurj
    (g := Hr ∘ F.symm)
    ((hR'.comp F.symm.contMDiff).contMDiffAt.mdifferentiableAt (by simp))
  have hfun : (Hr ∘ F.symm) ∘ F = Hr := by
    funext z
    simp only [Function.comp_apply, F.symm_apply_apply]
  rw [hfun] at hNat
  have hSInv : (F.symm : N → N) = edgeHamiltonianFlow Hs t := by
    funext z
    change edgeHamiltonianFlow Hs (-(-t)) z = _
    rw [neg_neg]
  have hgen : (fun q ↦ outgoingPairGenerator hR hsmall (t, q)) =
      (Hr ∘ F.symm) - Hs := by
    funext q
    change Hr (edgeHamiltonianFlow Hs t q) - Hs q = Hr (F.symm q) - Hs q
    rw [hSInv]
  rw [hgen, SmoothTwoForm.hamiltonianVectorField_sub
    ((hR'.comp F.symm.contMDiff).contMDiffAt.mdifferentiableAt (by simp))
    (hS.contMDiffAt.mdifferentiableAt (by simp))]
  have hval : outgoingPairRaw hR hsmall (t, p) = F (v t) := rfl
  rw [hval]
  have hpath :
      (fun u : ℝ ↦ outgoingPairRaw hR hsmall (u, p)) =
        (fun u : ℝ ↦ edgeHamiltonianFlow Hs (-(u : ℝ)) (v u)) := rfl
  rw [hpath]
  change mfderiv 𝓘(ℝ) I₂ (fun u : ℝ ↦ edgeHamiltonianFlow Hs (-u) (v u)) t
       (1 : ℝ) =
       (σedge).hamiltonianVectorField (Hr ∘ F.symm) (F (v t)) -
       (σedge).hamiltonianVectorField Hs (F (v t))
  rw [← hNat]
  simpa only [edgeHamiltonianField, sub_eq_add_neg] using hneg

/-- Form preservation of the same native pair action at every real time. -/
theorem outgoingPairRaw_mpullback (t : ℝ) :
    SmoothForm.mpullback (fun p ↦ outgoingPairRaw hR hsmall (t, p))
        ((contMDiff_outgoingPairRaw hR hsmall).comp
          (contMDiff_const.prodMk contMDiff_id)) σedge = σedge := by
  let D := nativeTraceSphereEndData hR hsmall
  let rot := edgeHamiltonianTimeDiffeomorph (nativeSphereEndRotationHamiltonian D)
    (contMDiff_nativeSphereEndRotationHamiltonian D) t
  let shear := edgeHamiltonianTimeDiffeomorph
    (nativeSphereEndShearHamiltonian D.angularParameter D.scale)
    (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale) (-t)
  change SmoothForm.mpullback (shear ∘ rot) (shear.contMDiff.comp rot.contMDiff) σedge = σedge
  rw [← SmoothForm.mpullback_mpullback rot shear rot.contMDiff shear.contMDiff σedge,
    edgeHamiltonianTimeDiffeomorph_mpullback
      (contMDiff_nativeSphereEndShearHamiltonian D.parameter_gt_one D.scale) (-t),
    edgeHamiltonianTimeDiffeomorph_mpullback
      (contMDiff_nativeSphereEndRotationHamiltonian D) t]

/-- Lift the symplectic slice identity to the literal full dart product. -/
theorem outgoingPairUpdate_raw_mpullback (t : ℝ) :
    SmoothForm.mpullback (outgoingPairUpdate e (outgoingPairRaw hR hsmall) t)
      ((contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)).comp
        (contMDiff_const.prodMk contMDiff_id)) Form = Form := by
  let F := outgoingPairUpdate e (outgoingPairRaw hR hsmall) t
  let Φ := fun p : N ↦ outgoingPairRaw hR hsmall (t, p)
  have hF : ContMDiff Iₛ Iₛ ∞ F :=
    (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hΦ : ContMDiff I₂ I₂ ∞ Φ :=
    (contMDiff_outgoingPairRaw hR hsmall).comp (contMDiff_const.prodMk contMDiff_id)
  calc
    SmoothForm.mpullback F hF Form =
        SmoothForm.mpullback F hF (∑ f : E, SmoothForm.mpullback
          (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge) :=
      congrArg (fun α : SmoothTwoForm Iₛ X ↦ SmoothForm.mpullback F hF α)
        (sphereProductForm_eq_nativeEndPairs (E := E))
    _ = ∑ f : E, SmoothForm.mpullback F hF (SmoothForm.mpullback
        (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge) := by
      rw [map_sum]
    _ = ∑ f : E, SmoothForm.mpullback
        (nativeEndPairRead f) (contMDiff_nativeEndPairRead f) σedge := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f = e
      · subst f
        have he : nativeEndPairRead e ∘ F = Φ ∘ nativeEndPairRead e := by
          funext x
          exact nativeEndPairRead_outgoingPairUpdate e (outgoingPairRaw hR hsmall) t x
        rw [SmoothForm.mpullback_mpullback_of_comp_eq
          hF (contMDiff_nativeEndPairRead e) (contMDiff_nativeEndPairRead e) hΦ he σedge,
          outgoingPairRaw_mpullback hR hsmall t]
      · have he : nativeEndPairRead f ∘ F = nativeEndPairRead f := by
          funext x
          simp [F, nativeEndPairRead, outgoingPairUpdate, hf]
        rw [SmoothForm.mpullback_mpullback F (nativeEndPairRead f)
          hF (contMDiff_nativeEndPairRead f) σedge]
        apply Subtype.ext
        simp only [SmoothForm.coe_mpullback, he]
    _ = Form := (sphereProductForm_eq_nativeEndPairs (E := E)).symm

/-- The generator on the original full product only reads the two selected
darts. Inactive coordinates have zero Hamiltonian velocity for this term. -/
def outgoingEdgeGenerator (p : ℝ × X) : ℝ :=
  outgoingPairGenerator hR hsmall (p.1, nativeEndPairRead e p.2)

theorem contMDiff_outgoingEdgeGenerator :
    ContMDiff (𝓘(ℝ).prod Iₛ) 𝓘(ℝ) ∞ (outgoingEdgeGenerator hR hsmall e) :=
  (contMDiff_outgoingPairGenerator hR hsmall).comp
    (contMDiff_fst.prodMk ((contMDiff_nativeEndPairRead e).comp contMDiff_snd))

/-- The transported Hamiltonian formula, before the final-frame gauge of C.
The first term is the actual velocity generator of the original edge map. -/
def outgoingPhysicalHamiltonian (P : StripData Form) (p : ℝ × X) : ℝ :=
  outgoingEdgeGenerator hR hsmall e p +
    P.hamiltonian (p.1, outgoingPairUpdate e (outgoingPairRawInv hR hsmall) p.1 p.2)

theorem contMDiff_outgoingPhysicalHamiltonian (P : StripData Form) :
    ContMDiff (𝓘(ℝ).prod Iₛ) 𝓘(ℝ) ∞
      (outgoingPhysicalHamiltonian hR hsmall e P) :=
  (contMDiff_outgoingEdgeGenerator hR hsmall e).add
    (P.hamiltonian.contMDiff.comp
      (contMDiff_fst.prodMk
        (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRawInv hR hsmall))))

/-- The transported Hamiltonian after using C's single held final frame.
The sign of C's counterterm matches inverse reinsertion by F_C(1,t). -/
def outgoingFinalHamiltonian (P : StripData Form) (p : ℝ × X) : ℝ :=
  let z := chordFlow C 1 p.1 p.2
  outgoingPhysicalHamiltonian hR hsmall e P (p.1, z) - C.hamiltonian (p.1, z)

theorem contMDiff_outgoingFinalHamiltonian (P : StripData Form) :
    ContMDiff (𝓘(ℝ).prod Iₛ) 𝓘(ℝ) ∞
      (outgoingFinalHamiltonian C hR hsmall e P) := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hZ : ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞
      (fun p : ℝ × X ↦ chordFlow C 1 p.1 p.2) :=
    (chordFlow_contMDiff C hσ).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  exact ((contMDiff_outgoingPhysicalHamiltonian hR hsmall e P).sub
    C.hamiltonian.contMDiff).comp (contMDiff_fst.prodMk hZ)

open NativeCylindricalReindex

/-- The exact product-coordinate path has constant inactive dart factors. -/
theorem coordinates_outgoingPairUpdate (f : ℝ × N → N) (t : ℝ) (x : X) :
    coordinates e (outgoingPairUpdate e f t x) =
      (f (t, (coordinates e x).1), (coordinates e x).2) := by
  apply Prod.ext
  · exact nativeEndPairRead_outgoingPairUpdate e f t x
  · funext d
    simp [coordinates, outgoingPairUpdate, d.property]

/-- Hamiltonian generation on the full labelled dart product, not just on
the two changing coordinates. This uses the checked global symplectic
coordinate split with the actual remaining darts. -/
theorem outgoingPairUpdate_raw_generator (t : ℝ) (x : X) :
    mfderiv 𝓘(ℝ) Iₛ
        (fun u : ℝ ↦ outgoingPairUpdate e (outgoingPairRaw hR hsmall) u x)
        t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ outgoingEdgeGenerator hR hsmall e (t, y))
        (outgoingPairUpdate e (outgoingPairRaw hR hsmall) t x) := by
  let z : ℝ → X := fun u ↦ outgoingPairUpdate e (outgoingPairRaw hR hsmall) u x
  let v : ℝ → N := fun u ↦ outgoingPairRaw hR hsmall (u, (coordinates e x).1)
  let unchanged := (coordinates e x).2
  let w : ℝ → Compact e := fun u ↦ (v u, unchanged)
  let K : N → ℝ := fun p ↦ outgoingPairGenerator hR hsmall (t, p)
  let FK : Compact e → ℝ := K ∘ Prod.fst
  let hEdge := (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  let hRest := (sphereProductForm_isSymplectic (RemainingDart e)).isNondegenerate
  let hProd := ((isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).prod
    (sphereProductForm_isSymplectic (RemainingDart e))).isNondegenerate
  let hNat := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hCoord : coordinates e ∘ z = w := by
    funext u
    exact coordinates_outgoingPairUpdate e (outgoingPairRaw hR hsmall) u x
  have hKt : ContMDiff I₂ 𝓘(ℝ) ∞ K :=
    (contMDiff_outgoingPairGenerator hR hsmall).comp (contMDiff_const.prodMk contMDiff_id)
  have hFK : ContMDiff (compactModel e) 𝓘(ℝ) ∞ FK := hKt.comp contMDiff_fst
  have hzero := hRest.isHamiltonianVectorField_hamiltonianVectorField
    (fun _ : RemainingDart e → UnitSphere ↦ (0 : ℝ))
  have hp := (hEdge.isHamiltonianVectorField_hamiltonianVectorField K).prod hzero
    (hKt.mdifferentiable (by simp))
    (contMDiff_const.mdifferentiable (by simp))
  have hprodVec :
      Manifold.prodVectorField (σedge.hamiltonianVectorField K)
          (fun _ : RemainingDart e → UnitSphere ↦ 0) =
        (compactForm e).hamiltonianVectorField FK := by
    apply hProd.isHamiltonianVectorField_iff_eq.1
    simpa only [SmoothTwoForm.hamiltonianVectorField_const, add_zero, FK, Function.comp_apply] using hp
  have hv : MDifferentiableAt 𝓘(ℝ) I₂ v t :=
    ((contMDiff_outgoingPairRaw hR hsmall).comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  have htgt := DFunLike.congr_fun (hv.hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ))
        (I' := sphereProductModel (RemainingDart e)) unchanged t)).mfderiv (1 : ℝ)
  have hwd : mfderiv 𝓘(ℝ) (compactModel e) w t (1 : ℝ) =
      (compactForm e).hamiltonianVectorField FK (w t) := by
    rw [← hprodVec]
    apply (Manifold.tangentSpaceProdEquiv (I := I₂)
      (J := sphereProductModel (RemainingDart e)) (w t)).injective
    rw [Manifold.tangentSpaceProdEquiv_prodVectorField]
    change ((mfderiv 𝓘(ℝ) (compactModel e) w t (1 : ℝ)).1,
      (mfderiv 𝓘(ℝ) (compactModel e) w t (1 : ℝ)).2) = (_, 0)
    rw [htgt]
    change (mfderiv 𝓘(ℝ) I₂ v t (1 : ℝ), 0) = (_, 0)
    rw [show mfderiv 𝓘(ℝ) I₂ v t (1 : ℝ) = σedge.hamiltonianVectorField K (v t)
      from outgoingPairRaw_generator hR hsmall t ((coordinates e x).1)]
  have hz : MDifferentiableAt 𝓘(ℝ) Iₛ z t :=
    ((contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)).comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  let D := coordinateDiffeomorph e
  have hsurj : Function.Surjective (mfderiv Iₛ (compactModel e) (coordinates e) (z t)) :=
    (D.isInvertible_mfderiv (by simp)).surjective
  have hinj : Function.Injective (mfderiv Iₛ (compactModel e) (coordinates e) (z t)) :=
    (D.isInvertible_mfderiv (by simp)).injective
  apply hinj
  have hmap := hNat.mfderiv_hamiltonianVectorField_comp hProd (contMDiff_coordinates e)
    (coordinates_mpullback e) hsurj (hFK.contMDiffAt.mdifferentiableAt (by simp))
  have hHere : (fun y ↦ outgoingEdgeGenerator hR hsmall e (t, y)) = FK ∘ coordinates e := rfl
  rw [hHere, hmap, ← mfderiv_comp_apply t
    ((contMDiff_coordinates e).contMDiffAt.mdifferentiableAt (by simp)) hz, hCoord]
  rw [hwd]
  exact congrArg ((compactForm e).hamiltonianVectorField FK) ((congrFun hCoord t).symm)

/-- The actual signed edge update and its inverse are globally smooth at
each fixed time; the inverse changes only the same original two darts. -/
def outgoingEdgeDiffeomorph (t : ℝ) : X ≃ₘ^∞⟮Iₛ, Iₛ⟯ X where
  toEquiv :=
    ⟨outgoingPairUpdate e (outgoingPairRaw hR hsmall) t,
      outgoingPairUpdate e (outgoingPairRawInv hR hsmall) t,
      fun x ↦ outgoingPairUpdate_comp e _ _ t x (outgoingPairRawInv_raw hR hsmall t),
      fun x ↦ outgoingPairUpdate_comp e _ _ t x (outgoingPairRaw_rawInv hR hsmall t)⟩
  contMDiff_toFun :=
    (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)).comp
      (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun :=
    (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRawInv hR hsmall)).comp
      (contMDiff_const.prodMk contMDiff_id)

/-- Time-dependent Hamiltonian coordinate change of the full physical
trajectory, retaining every point of the path before the cylindrical gauge. -/
theorem outgoingPhysicalHamiltonian_curve_defect (P : StripData Form)
    (u : ℝ → X) (t : ℝ) (hu : MDifferentiableAt 𝓘(ℝ) Iₛ u t) :
    mfderiv 𝓘(ℝ) Iₛ
      (fun r : ℝ ↦ outgoingPairUpdate e (outgoingPairRaw hR hsmall) r (u r))
      t (1 : ℝ) -
    Form.hamiltonianVectorField (fun y ↦ outgoingPhysicalHamiltonian hR hsmall e P (t, y))
      (outgoingPairUpdate e (outgoingPairRaw hR hsmall) t (u t)) =
    mfderiv Iₛ Iₛ (outgoingEdgeDiffeomorph hR hsmall e t) (u t)
      (mfderiv 𝓘(ℝ) Iₛ u t (1 : ℝ) -
        Form.hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) (u t)) := by
  let Ψ : ℝ × X → X := fun p ↦ outgoingPairUpdate e (outgoingPairRaw hR hsmall) p.1 p.2
  let F := outgoingEdgeDiffeomorph hR hsmall e t
  let H : X → ℝ := fun y ↦ P.hamiltonian (t, y)
  let K : X → ℝ := fun y ↦ outgoingEdgeGenerator hR hsmall e (t, y)
  let hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hH : ContMDiff Iₛ 𝓘(ℝ) ∞ H :=
    P.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hK : ContMDiff Iₛ 𝓘(ℝ) ∞ K :=
    (contMDiff_outgoingEdgeGenerator hR hsmall e).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hΨ : MDifferentiableAt (𝓘(ℝ).prod Iₛ) Iₛ Ψ (t, u t) :=
    (contMDiff_outgoingPairUpdate e _ (contMDiff_outgoingPairRaw hR hsmall)).contMDiffAt.mdifferentiableAt (by simp)
  have hId : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_id t
  have hChain := DFunLike.congr_fun
    (hΨ.hasMFDerivAt.comp t (hId.prodMk hu.hasMFDerivAt)).mfderiv (1 : ℝ)
  have hParts := mfderiv_prod_eq_add_apply
    (v := (show TangentSpace (𝓘(ℝ).prod Iₛ) (t, u t) from
      (1, mfderiv 𝓘(ℝ) Iₛ u t (1 : ℝ)))) hΨ
  have hFirst :
      mfderiv 𝓘(ℝ) Iₛ (fun r : ℝ ↦ Ψ (r, u t)) t (1 : ℝ) =
        Form.hamiltonianVectorField K (F (u t)) :=
    outgoingPairUpdate_raw_generator hR hsmall e t (u t)
  have hFsurj : Function.Surjective (mfderiv Iₛ Iₛ F (u t)) := by
    intro w
    exact ⟨mfderiv Iₛ Iₛ F.symm (F (u t)) w,
      F.mfderiv_apply_mfderiv_symm_apply (by simp) (u t) w⟩
  have hNat := hσ.mfderiv_hamiltonianVectorField_comp hσ F.contMDiff
    (outgoingPairUpdate_raw_mpullback hR hsmall e t) hFsurj
    (g := H ∘ F.symm)
    ((hH.comp F.symm.contMDiff).contMDiffAt.mdifferentiableAt (by simp))
  have hComp : (H ∘ F.symm) ∘ F = H := by
    funext y
    simp only [Function.comp_apply, F.symm_apply_apply]
  rw [hComp] at hNat
  change mfderiv 𝓘(ℝ) Iₛ (fun r : ℝ ↦ Ψ (r, u r)) t (1 : ℝ) -
    Form.hamiltonianVectorField (K + H ∘ F.symm) (F (u t)) =
    mfderiv Iₛ Iₛ F (u t)
      (mfderiv 𝓘(ℝ) Iₛ u t (1 : ℝ) - Form.hamiltonianVectorField H (u t))
  rw [hChain.trans hParts, hFirst, SmoothTwoForm.hamiltonianVectorField_add
    (hK.contMDiffAt.mdifferentiableAt (by simp))
    ((hH.comp F.symm.contMDiff).contMDiffAt.mdifferentiableAt (by simp)),
    map_sub, hNat]
  abel

/-- Full-chord equation readback under the actual final-frame change. We
differentiate the inverse reinsertion (F_C(1,t)), so its velocity is the
actual *positive* cylindrical Hamiltonian field. -/
theorem outgoingFinalHamiltonian_curve_derivative_iff (P : StripData Form)
    (u : ℝ → X) (t : ℝ) (hu : MDifferentiableAt 𝓘(ℝ) Iₛ u t) :
    (mfderiv 𝓘(ℝ) Iₛ
        (fun r : ℝ ↦ outgoingCompactBoundaryRaw C hR hsmall e (r, u r)) t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ outgoingFinalHamiltonian C hR hsmall e P (t, y))
        (outgoingCompactBoundaryRaw C hR hsmall e (t, u t))) ↔
    (mfderiv 𝓘(ℝ) Iₛ u t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) (u t)) := by
  let z : ℝ → X := fun r ↦ outgoingPairUpdate e (outgoingPairRaw hR hsmall) r (u r)
  let w : ℝ → X := fun r ↦ outgoingCompactBoundaryRaw C hR hsmall e (r, u r)
  let hω := sphereProductForm_isSymplectic (Dart E)
  let A := chordFlow C 1 t
  let E₀ := chordFinalFrameTransport C hω.isNondegenerate (w t) t
  let H : X → ℝ := fun y ↦ outgoingPhysicalHamiltonian hR hsmall e P (t, y)
  let HC : X → ℝ := fun y ↦ C.hamiltonian (t, y)
  let G : X → ℝ := H - HC
  have hFlow : (fun r : ℝ ↦ chordFlow C 1 r (w r)) = z := by
    funext r
    change chordFlow C 1 r (chordFlow C r 1 (z r)) = z r
    rw [chordFlow_trans C hω.isNondegenerate, chordFlow_self]
  have hAt : A (w t) = z t := congrFun hFlow t
  have hwm : MDifferentiableAt 𝓘(ℝ) Iₛ w t :=
    ((contMDiff_outgoingCompactBoundaryRaw C hR hsmall e).contMDiffAt.mdifferentiableAt
      (by simp)).comp t (mdifferentiableAt_id.prodMk hu)
  have hId : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_id t
  have hd := DFunLike.congr_fun
    (hasMFDerivAt_timeDependentFlowOf_comp
      (chordVectorField_complete C hω.isNondegenerate)
      ((chordVectorField_smooth C hω.isNondegenerate).of_le (by simp))
      hId hwm.hasMFDerivAt 1).mfderiv (1 : ℝ)
  change mfderiv 𝓘(ℝ) Iₛ (fun r : ℝ ↦ chordFlow C 1 r (w r)) t (1 : ℝ) =
    mfderiv Iₛ Iₛ A (w t) (mfderiv 𝓘(ℝ) Iₛ w t (1 : ℝ)) +
      1 • Form.hamiltonianVectorField HC (A (w t)) at hd
  rw [hFlow, ← chordFinalFrameTransport_apply C hω.isNondegenerate, one_smul] at hd
  have hHs : ContMDiff Iₛ 𝓘(ℝ) ∞ H :=
    (contMDiff_outgoingPhysicalHamiltonian hR hsmall e P).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hCs : ContMDiff Iₛ 𝓘(ℝ) ∞ HC :=
    C.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hGs : ContMDiff Iₛ 𝓘(ℝ) ∞ G := hHs.sub hCs
  have hAmd : MDifferentiableAt Iₛ Iₛ A (w t) :=
    ((chordFlow_contMDiff C hω.isNondegenerate).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.mdifferentiableAt (by simp)
  have hNat : E₀ (Form.hamiltonianVectorField (G ∘ A) (w t)) =
      Form.hamiltonianVectorField G (A (w t)) := by
    apply hω.isNondegenerate.map_hamiltonianVectorField_of_eval₂ hω.isNondegenerate
    · obtain ⟨v, hv⟩ := E₀.surjective (Form.hamiltonianVectorField G (A (w t)))
      exact ⟨v, hv⟩
    · exact chordFinalFrameTransport_area C hω (w t) t
    · intro v
      rw [show E₀ v = mfderiv Iₛ Iₛ A (w t) v from
        chordFinalFrameTransport_apply C hω.isNondegenerate (w t) t v]
      exact (mvfderiv_comp_apply (w t)
        (hGs.contMDiffAt.mdifferentiableAt (by simp)) hAmd v).symm
  have hTrans :
      E₀ (mfderiv 𝓘(ℝ) Iₛ w t (1 : ℝ) -
          Form.hamiltonianVectorField (G ∘ A) (w t)) =
        mfderiv 𝓘(ℝ) Iₛ z t (1 : ℝ) -
          Form.hamiltonianVectorField H (z t) := by
    rw [map_sub, hNat, hd, show G = H - HC from rfl,
      SmoothTwoForm.hamiltonianVectorField_sub
        (hHs.contMDiffAt.mdifferentiableAt (by simp))
        (hCs.contMDiffAt.mdifferentiableAt (by simp)), hAt]
    abel
  have hp := outgoingPhysicalHamiltonian_curve_defect hR hsmall e P u t hu
  let F := outgoingEdgeDiffeomorph hR hsmall e t
  have hFInj : Function.Injective (mfderiv Iₛ Iₛ F (u t)) :=
    (F.isInvertible_mfderiv (by simp)).injective
  change (mfderiv 𝓘(ℝ) Iₛ w t (1 : ℝ) =
    Form.hamiltonianVectorField (G ∘ A) (w t)) ↔ _
  constructor
  · intro h
    have hz := hTrans.symm.trans (by rw [h, sub_self, map_zero])
    apply sub_eq_zero.mp
    apply hFInj
    rw [← hp]
    exact hz.trans (map_zero _).symm
  · intro h
    have hz := hp.trans (by rw [h, sub_self, map_zero])
    apply sub_eq_zero.mp
    apply E₀.injective
    rw [hTrans, hz, map_zero]

def outgoingCompactBoundaryInversePath (x : C(ChordInterval, X)) : C(ChordInterval, X) :=
  ⟨fun t ↦ outgoingCompactBoundaryRawInv C hR hsmall e ((t : ℝ), x t),
    (contMDiff_outgoingCompactBoundaryRawInv C hR hsmall e).continuous.comp
      (continuous_subtype_val.prodMk x.continuous)⟩

/-- An equivalence on complete paths, not a map on endpoint values only. -/
def outgoingCompactBoundaryPathEquiv :
    C(ChordInterval, X) ≃ C(ChordInterval, X) where
  toFun := outgoingCompactBoundaryPath C hR hsmall e
  invFun := outgoingCompactBoundaryInversePath C hR hsmall e
  left_inv x := by
    ext t
    exact outgoingCompactBoundaryRawInv_raw C hR hsmall e (t : ℝ) (x t)
  right_inv x := by
    ext t
    exact outgoingCompactBoundaryRaw_rawInv C hR hsmall e (t : ℝ) (x t)

private theorem outgoingCompactBoundaryPath_clamp (x : C(ChordInterval, X))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (outgoingCompactBoundaryPath C hR hsmall e x ∘ chordParameter) t =
      outgoingCompactBoundaryRaw C hR hsmall e (t, (x ∘ chordParameter) t) := by
  change outgoingCompactBoundaryRaw C hR hsmall e
    ((chordParameter t : ℝ), x (chordParameter t)) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]

private theorem outgoingCompactBoundaryInversePath_clamp (x : C(ChordInterval, X))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (outgoingCompactBoundaryInversePath C hR hsmall e x ∘ chordParameter) t =
      outgoingCompactBoundaryRawInv C hR hsmall e (t, (x ∘ chordParameter) t) := by
  change outgoingCompactBoundaryRawInv C hR hsmall e
    ((chordParameter t : ℝ), x (chordParameter t)) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]

theorem outgoingCompactBoundaryPath_smooth (x : C(ChordInterval, X))
    (hx : ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ) Iₛ ∞
      (outgoingCompactBoundaryPath C hR hsmall e x ∘ chordParameter) (Icc 0 1) :=
  ((contMDiff_outgoingCompactBoundaryRaw C hR hsmall e).comp_contMDiffOn
      (contMDiff_id.contMDiffOn.prodMk hx)).congr
    (fun _ ht ↦ outgoingCompactBoundaryPath_clamp C hR hsmall e x ht)

theorem outgoingCompactBoundaryInversePath_smooth (x : C(ChordInterval, X))
    (hx : ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ) Iₛ ∞
      (outgoingCompactBoundaryInversePath C hR hsmall e x ∘ chordParameter) (Icc 0 1) :=
  ((contMDiff_outgoingCompactBoundaryRawInv C hR hsmall e).comp_contMDiffOn
      (contMDiff_id.contMDiffOn.prodMk hx)).congr
    (fun _ ht ↦ outgoingCompactBoundaryInversePath_clamp C hR hsmall e x ht)

theorem outgoingCompactBoundaryPath_smooth_iff (x : C(ChordInterval, X)) :
    ContMDiffOn 𝓘(ℝ) Iₛ ∞
      (outgoingCompactBoundaryPath C hR hsmall e x ∘ chordParameter) (Icc 0 1) ↔
    ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1) := by
  refine ⟨fun h ↦ ?_, outgoingCompactBoundaryPath_smooth C hR hsmall e x⟩
  have hs := outgoingCompactBoundaryInversePath_smooth C hR hsmall e _ h
  have hp := (outgoingCompactBoundaryPathEquiv C hR hsmall e).left_inv x
  change outgoingCompactBoundaryInversePath C hR hsmall e
    (outgoingCompactBoundaryPath C hR hsmall e x) = x at hp
  simpa only [hp] using hs

/-- Exact differential-equation readback on the unclamped interior of each
complete path. The proof uses the actual two flow maps, not endpoints alone. -/
theorem outgoingCompactBoundaryPath_equation_iff (P : StripData Form)
    (x : C(ChordInterval, X)) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1)) :
    (mfderiv 𝓘(ℝ) Iₛ
        (outgoingCompactBoundaryPath C hR hsmall e x ∘ chordParameter) t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ outgoingFinalHamiltonian C hR hsmall e P (t, y))
        (outgoingCompactBoundaryPath C hR hsmall e x (chordParameter t))) ↔
    (mfderiv 𝓘(ℝ) Iₛ (x ∘ chordParameter) t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) (x (chordParameter t))) := by
  have hn : Icc 0 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hg :
      (outgoingCompactBoundaryPath C hR hsmall e x ∘ chordParameter) =ᶠ[𝓝 t]
        (fun r : ℝ ↦ outgoingCompactBoundaryRaw C hR hsmall e (r, (x ∘ chordParameter) r)) := by
    filter_upwards [hn] with r hr
    exact outgoingCompactBoundaryPath_clamp C hR hsmall e x hr
  rw [hg.mfderiv_eq (I := 𝓘(ℝ)) (I' := Iₛ),
    outgoingCompactBoundaryPath_clamp C hR hsmall e x (Ioo_subset_Icc_self ht)]
  exact outgoingFinalHamiltonian_curve_derivative_iff C hR hsmall e P
    (x ∘ chordParameter) t ((hx.mdifferentiableOn (by simp)).mdifferentiableAt hn)

/-- Complete original chord paths with the transported Hamiltonian and the
literal outgoing compact pair. A compatible complex structure is not
needed for the chord equation itself. -/
abbrev OutgoingCompactTransportedChord (P : StripData Form) (Γ : Set X) (s : Finset E) :=
  {x : C(ChordInterval, X) //
    x chordStart ∈ chordFinalLower C Γ ∧
    x chordFinish ∈ (nativeTraceEndStageBrane hR hsmall e (insert e s, true)).support ∧
    ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) Iₛ (x ∘ chordParameter) t (1 : ℝ) =
      Form.hamiltonianVectorField (fun y ↦ outgoingFinalHamiltonian C hR hsmall e P (t, y))
        (x (chordParameter t))}

private theorem mem_outgoingCompactBoundaryImage_iff (t : ChordInterval) (x : X) (L : Set X) :
    outgoingCompactBoundaryTransport C hR hsmall e t x ∈
      outgoingCompactBoundaryTransport C hR hsmall e t '' L ↔ x ∈ L := by
  constructor
  · rintro ⟨y, hy, hEq⟩
    have h := congrArg (fun p ↦ outgoingCompactBoundaryRawInv C hR hsmall e ((t : ℝ), p)) hEq
    change outgoingCompactBoundaryRawInv C hR hsmall e
      ((t : ℝ), outgoingCompactBoundaryRaw C hR hsmall e ((t : ℝ), y)) =
      outgoingCompactBoundaryRawInv C hR hsmall e
      ((t : ℝ), outgoingCompactBoundaryRaw C hR hsmall e ((t : ℝ), x)) at h
    rw [outgoingCompactBoundaryRawInv_raw, outgoingCompactBoundaryRawInv_raw] at h
    exact h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The full chord bijection for the same held comparison. Its underlying
maps are the explicit clocked coordinate transport and its true inverse. -/
def outgoingCompactTransportedChordEquiv (P : StripData Form) (Γ : Set X) (s : Finset E) :
    HamiltonianChord P Γ (edgeStage (insert e s)) ≃
      OutgoingCompactTransportedChord C hR hsmall e P Γ s := by
  have hp := outgoingCompactBoundaryTransport_ordered_support C hR hsmall e Γ s
  have hb (x : C(ChordInterval, X)) :
      (outgoingCompactBoundaryPath C hR hsmall e x chordStart ∈ chordFinalLower C Γ) ↔
        x chordStart ∈ Γ := by
    rw [← congrArg Prod.fst hp]
    exact mem_outgoingCompactBoundaryImage_iff C hR hsmall e chordStart _ Γ
  have ht (x : C(ChordInterval, X)) :
      (outgoingCompactBoundaryPath C hR hsmall e x chordFinish ∈
        (nativeTraceEndStageBrane hR hsmall e (insert e s, true)).support) ↔
        x chordFinish ∈ edgeStage (insert e s) := by
    rw [← congrArg Prod.snd hp]
    exact mem_outgoingCompactBoundaryImage_iff C hR hsmall e chordFinish _ _
  let T := outgoingCompactBoundaryPathEquiv C hR hsmall e
  refine
    { toFun := fun x ↦ ⟨T x.val, (hb x.val).2 x.property.1,
        (ht x.val).2 x.property.2.1,
        (outgoingCompactBoundaryPath_smooth_iff C hR hsmall e x.val).2 x.property.2.2.1,
        fun t ht0 ↦ (outgoingCompactBoundaryPath_equation_iff C hR hsmall e P
          x.val t ht0 x.property.2.2.1).2 (x.property.2.2.2 t ht0)⟩
      invFun := fun y ↦ ?_
      left_inv := fun x ↦ Subtype.ext (T.left_inv x.val)
      right_inv := fun y ↦ Subtype.ext (T.right_inv y.val) }
  let x := T.symm y.val
  have he : outgoingCompactBoundaryPath C hR hsmall e x = y.val :=
    T.apply_symm_apply y.val
  have hs : ContMDiffOn 𝓘(ℝ) Iₛ ∞ (x ∘ chordParameter) (Icc 0 1) :=
    (outgoingCompactBoundaryPath_smooth_iff C hR hsmall e x).1
      (he.symm ▸ y.property.2.2.1)
  exact ⟨x, (hb x).1 (he.symm ▸ y.property.1),
    (ht x).1 (he.symm ▸ y.property.2.1), hs, fun t ht0 ↦
      (outgoingCompactBoundaryPath_equation_iff C hR hsmall e P x t ht0 hs).1
        (he.symm ▸ y.property.2.2.2 t ht0)⟩

open AlgebraicTopology CategoryTheory CoefficientTransport

section Coefficients

variable {V : Type} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hC" => chordTimeOneHomeomorph (I := Iₛ) (form := Form) C hω
local notation "HC" => chordTimeOneHomotopic (I := Iₛ) (form := Form) C hω
local notation "Old" => GraphCoefficients.labels G
local notation "New" => GraphCoefficients.nativeTraceEndImageLabels G hR hsmall e hC

def outgoingClockMap : C(ChordInterval × X, X) :=
  ⟨fun p ↦ outgoingCompactBoundaryTransport C hR hsmall e p.1 p.2,
    continuous_outgoingCompactBoundaryTransport C hR hsmall e⟩

def outgoingClockTime : Bool → ChordInterval
  | false => 0
  | true => 1

def outgoingClockOldLabel (s : Finset E) : Bool → Option (Finset E)
  | false => none
  | true => some (insert e s)

def outgoingClockNewLabel (s : Finset E) : Bool → Option (Finset E × Bool)
  | false => none
  | true => some (insert e s, true)

theorem outgoingClockMap_mapsTo (s : Finset E) (b : Bool) (x : X)
    (hx : x ∈ Old (outgoingClockOldLabel e s b)) :
    outgoingClockMap C hR hsmall e (outgoingClockTime b, x) ∈
      New (outgoingClockNewLabel e s b) := by
  cases b
  · change outgoingCompactBoundaryTransport C hR hsmall e 0 x ∈
      hC '' G.vertexConstraint
    exact ⟨x, hx, (outgoingCompactBoundaryTransport_zero C hR hsmall e x).symm⟩
  · change outgoingCompactBoundaryTransport C hR hsmall e 1 x ∈
      nativeTraceEdgeEndHomeomorph hR hsmall e '' edgeStage (insert e s)
    exact ⟨x, hx, (outgoingCompactBoundaryTransport_one C hR hsmall e x).symm⟩

/-- On each of the two actual boundary labels the clocked map carries
the original relative disc character to the specific existing mixed
character. At the lower endpoint it is C's flow; at the upper endpoint
it is exactly the selected surgery-sphere homeomorphism. -/
theorem outgoingClock_disc_character (s : Finset E) (b : Bool)
    (d : ↥((TopPair.ofSubset (X := TopCat.of X)
      (Old (outgoingClockOldLabel e s b))).singularHomology Zₘ 2)) :
    GraphCoefficients.nativeTraceEndImagePolygonDegrees G φ hR hsmall e hC HC
      (PolygonClass.disc (X := TopCat.of X) New (outgoingClockNewLabel e s b)
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (clockedSlice outgoingClockTime
            (outgoingClockMap C hR hsmall e) b)
            (clockedSlice_mapsTo outgoingClockTime Old (outgoingClockOldLabel e s)
              New (outgoingClockNewLabel e s) (outgoingClockMap C hR hsmall e)
              (outgoingClockMap_mapsTo C hR hsmall e G s) b)) Zₘ 2 d)) =
    GraphCoefficients.polygonDegrees G φ
      (PolygonClass.disc (X := TopCat.of X) Old (outgoingClockOldLabel e s b) d) := by
  rw [GraphCoefficients.nativeTraceEndImagePolygonDegrees_disc,
    GraphCoefficients.polygonDegrees_disc]
  cases b with
  | false =>
    let iso := imagePairIso G.vertexConstraint hC
    have he : TopPair.ofSubsetMap
        (clockedSlice outgoingClockTime (outgoingClockMap C hR hsmall e) false)
        (clockedSlice_mapsTo outgoingClockTime Old (outgoingClockOldLabel e s)
          New (outgoingClockNewLabel e s) (outgoingClockMap C hR hsmall e)
          (outgoingClockMap_mapsTo C hR hsmall e G s) false) = iso.hom := by
      apply TopPair.hom_ext_of_fst
      erw [TopPair.ofSubsetMap_fst, CoefficientTransport.imagePairIso_hom_fst]
      apply TopCat.ext
      intro x
      exact outgoingCompactBoundaryTransport_zero C hR hsmall e x
    rw [he]
    change (imageBrane G.vertexConstraint hC HC (GraphCoefficients.branes G φ none)).evaluate
      (TopPair.singularHomologyMap iso.hom Zₘ 2 d) =
        (GraphCoefficients.branes G φ none).evaluate d
    rw [imageBrane_evaluate]
    apply congrArg (GraphCoefficients.branes G φ none).evaluate
    change (TopPair.singularHomologyMap iso.hom Zₘ 2 ≫
      TopPair.singularHomologyMap iso.inv Zₘ 2) d = d
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  | true =>
    let Φ := nativeTraceEdgeEndHomeomorph hR hsmall e
    let iso := imagePairIso (edgeStage (insert e s)) Φ
    have he : TopPair.ofSubsetMap
        (clockedSlice outgoingClockTime (outgoingClockMap C hR hsmall e) true)
        (clockedSlice_mapsTo outgoingClockTime Old (outgoingClockOldLabel e s)
          New (outgoingClockNewLabel e s) (outgoingClockMap C hR hsmall e)
          (outgoingClockMap_mapsTo C hR hsmall e G s) true) = iso.hom := by
      apply TopPair.hom_ext_of_fst
      erw [TopPair.ofSubsetMap_fst, CoefficientTransport.imagePairIso_hom_fst]
      apply TopCat.ext
      intro x
      exact outgoingCompactBoundaryTransport_one C hR hsmall e x
    rw [he]
    let β := GraphCoefficients.branes G φ (some (insert e s))
    change (imageBrane (edgeStage (insert e s)) Φ
      ⟨nativeTraceEdgeEndHomotopy hR hsmall e⟩ β).evaluate
        (TopPair.singularHomologyMap iso.hom Zₘ 2 d) = β.evaluate d
    rw [imageBrane_evaluate]
    apply congrArg β.evaluate
    change (TopPair.singularHomologyMap iso.hom Zₘ 2 ≫
      TopPair.singularHomologyMap iso.inv Zₘ 2) d = d
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id, ModuleCat.id_apply]

/-- Difference of the actual original and outgoing integral evaluations on
a compactified square. The labels and the two full boundary transforms are
the same as in the held compact comparison. -/
def outgoingCompactDegreeDifference (s : Finset E)
    (u : C(ChordInterval × ChordInterval, X))
    (h₀ : ∀ r, u (r, 0) ∈ G.vertexConstraint)
    (h₁ : ∀ r, u (r, 1) ∈ edgeStage (insert e s)) : E → ℤ :=
  GraphCoefficients.nativeTraceEndImagePolygonDegrees G φ hR hsmall e hC HC
    (signedSquareClass New (outgoingClockNewLabel e s false)
      (outgoingClockNewLabel e s true)
      ((outgoingClockMap C hR hsmall e).comp (clockedSquare u))
      (clockedSquare_image_side outgoingClockTime Old (outgoingClockOldLabel e s)
        New (outgoingClockNewLabel e s) (outgoingClockMap C hR hsmall e)
        (outgoingClockMap_mapsTo C hR hsmall e G s) u 0 false rfl h₀)
      (clockedSquare_image_side outgoingClockTime Old (outgoingClockOldLabel e s)
        New (outgoingClockNewLabel e s) (outgoingClockMap C hR hsmall e)
        (outgoingClockMap_mapsTo C hR hsmall e G s) u 1 true rfl h₁)) -
  GraphCoefficients.polygonDegrees G φ
    (signedSquareClass Old (outgoingClockOldLabel e s false)
      (outgoingClockOldLabel e s true) u h₀ h₁)

/-- One gauge compares the held evaluations on all squares with the complete
original chord paths. This uses the original integral normalizations and
the clocked change of variables, not a new outgoing character. -/
theorem exists_outgoingCompactOriginalEndpointGauge (P : StripData Form) (s : Finset E) :
    ∃ gauge : HamiltonianChord P G.vertexConstraint (edgeStage (insert e s)) → (E → ℤ),
      ∀ (x y : HamiltonianChord P G.vertexConstraint (edgeStage (insert e s)))
        (u : C(ChordInterval × ChordInterval, X))
        (h₀ : ∀ r, u (r, 0) ∈ G.vertexConstraint)
        (h₁ : ∀ r, u (r, 1) ∈ edgeStage (insert e s)),
        signedSquareEnd u 1 = x.val → signedSquareEnd u 0 = y.val →
        outgoingCompactDegreeDifference C hR hsmall e G φ s u h₀ h₁ =
          gauge x - gauge y := by
  let : SimplyConnectedSpace X := GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let x₀ : X := Classical.choice inferInstance
  exact exists_clockedSquare_endpoint_gauge outgoingClockTime
    Old (outgoingClockOldLabel e s) New (outgoingClockNewLabel e s)
    (outgoingClockMap C hR hsmall e) (outgoingClockMap_mapsTo C hR hsmall e G s)
    false true rfl rfl x₀
    (GraphCoefficients.polygonDegrees G φ)
    (GraphCoefficients.nativeTraceEndImagePolygonDegrees G φ hR hsmall e hC HC)
    (outgoingClock_disc_character C hR hsmall e G φ s)
    (fun x : HamiltonianChord P G.vertexConstraint (edgeStage (insert e s)) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)

end Coefficients

section OriginalSelectedMember

open NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData

variable {Jref : SmoothAlmostComplexStructure Iₛ X}
  (hRef : Form.Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ X)
  (hUpper : ∀ i, Form.Compatible (upper i))
  {a : Dart E → Vec3} {U : Set X}

/-- The actual ordered pair in the compact comparison is the seed's
final-frame lower support and the original outgoing trace support. On the
literal retained member its flow equals the seed flow because they have
the same Hamiltonian. This accepts the already held parameter verbatim. -/
theorem selectedOutgoingCompactBoundarySupport
    (Q : EndFamily hRef upper hUpper a U) (p : HilbertParameters)
    (Γ : Set X) (s : Finset E) :
    let i : Finset E × Bool := (insert e s, true)
    let Cₛ := Q.data p i
    (outgoingCompactBoundaryTransport Cₛ hR hsmall e 0 '' Γ,
      outgoingCompactBoundaryTransport Cₛ hR hsmall e 1 '' edgeStage (insert e s)) =
      (chordFinalLower (originalHeightData hRef upper hUpper a i) Γ,
        (nativeTraceEndStageBrane hR hsmall e i).support) := by
  dsimp only
  exact outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian
    (Q.data p (insert e s, true)) hR hsmall e
    (originalHeightData hRef upper hUpper a (insert e s, true))
    (Q.sameHamiltonian p (insert e s, true)) Γ s

end OriginalSelectedMember

/-- info: 'JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingCompactBoundaryTransport_ordered_support

/-- info: 'JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian

/-- info: 'JainFirst.Pairwise.outgoingFinalHamiltonian_curve_derivative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFinalHamiltonian_curve_derivative_iff

/-- info: 'JainFirst.Pairwise.outgoingCompactTransportedChordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingCompactTransportedChordEquiv

/-- info: 'JainFirst.Pairwise.outgoingClock_disc_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingClock_disc_character

/-- info: 'JainFirst.Pairwise.exists_outgoingCompactOriginalEndpointGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_outgoingCompactOriginalEndpointGauge

/-- info: 'JainFirst.Pairwise.selectedOutgoingCompactBoundarySupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedOutgoingCompactBoundarySupport

end JainFirst.Pairwise
