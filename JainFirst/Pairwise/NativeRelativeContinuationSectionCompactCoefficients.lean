module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-!
# Actual compact relative coefficients from the retained finite readout

The original joint Hamiltonian and structure fields supply the parameter
regularity. The finite readout, its genuine source first jet, and its open
injective domain belong to the same supplied tube, with its radius and weight
unchanged. No smoothness or native readback of the resulting coefficients is
assumed. The bounded source clock is exact on one finite-neck neighborhood.
Openness of the retained background domain and properness of its feature
space remain the downstream section's chart inputs; this module constructs
the four coefficient proofs, not those chart facts or a new tube.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open NativeRelativeContinuation NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))

namespace Coefficients

section Ambient

variable {E H M A P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (i : M → A) (normalize : A → M) (D : P → ContinuationData form)

/-- Ambient extension of the actual structure at every original parameter. -/
def parameterAmbientStructure (q : (P × Point) × A) : A →L[ℝ] A :=
  continuationSpatialAmbientStructure i normalize (D q.1.1).complexStructure (q.1.2, q.2)

/-- Ambient vector field of the actual Hamiltonian at every original parameter. -/
def parameterAmbientHamiltonian (q : (P × Point) × A) : A :=
  continuationSpatialAmbientHamiltonian (form := form) i normalize
    (D q.1.1).hamiltonian (q.1.2, q.2)

theorem contDiffOn_parameterAmbientStructure [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ A]
    {O : Set A} (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hJ : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, Point)).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (P × Point) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((D q.1.1).complexStructure.tangentEndomorphism (q.1.2, q.2)))) :
    ContDiffOn ℝ ∞ (parameterAmbientStructure i normalize D) (univ ×ˢ O) := by
  let V : Set ((P × Point) × A) := univ ×ˢ O
  apply contDiffOn_clm_apply.2
  intro w
  let v (y : A) : TangentBundle 𝓘(ℝ, A) A := ⟨y, w⟩
  have hv : ContMDiff 𝓘(ℝ, A) (𝓘(ℝ, A)).tangent ∞ v :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, A) w ∞
  have hNw : ContMDiffOn 𝓘(ℝ, A) I.tangent ∞
      (fun y : A ↦ (⟨normalize y, mfderiv 𝓘(ℝ, A) I normalize y w⟩ : TangentBundle I M)) O := by
    have hd := (hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn).comp
      hv.contMDiffOn (fun y hy ↦ hy)
    refine hd.congr fun y hy ↦ ?_
    change (⟨normalize y, mfderiv 𝓘(ℝ, A) I normalize y w⟩ : TangentBundle I M) =
      ⟨normalize y, mfderivWithin 𝓘(ℝ, A) I normalize O y w⟩
    rw [mfderivWithin_of_isOpen hO hy]
  have hy : ContMDiffOn 𝓘(ℝ, (P × Point) × A) 𝓘(ℝ, A) ∞
      (Prod.snd : (P × Point) × A → A) V := contDiff_snd.contDiffOn.contMDiffOn
  have hx := hN.comp hy (fun _ hz ↦ hz.2)
  have ht : ContMDiffOn 𝓘(ℝ, (P × Point) × A) (𝓘(ℝ, P).prod 𝓘(ℝ, Point)) ∞
      (Prod.fst : (P × Point) × A → P × Point) V :=
    contDiff_fst.fst.contDiffOn.contMDiffOn.prodMk contDiff_fst.snd.contDiffOn.contMDiffOn
  have hEnd := hJ.comp_contMDiffOn (ht.prodMk hx)
  have hVec := hNw.comp hy (fun _ hz ↦ hz.2)
  have hOut := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hEnd.clm_bundle_apply hVec)
  refine hOut.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    ((D q.1.1).complexStructure.tangentEndomorphism (q.1.2, normalize q.2)
      (mfderiv 𝓘(ℝ, A) I normalize q.2 w))).symm

theorem contDiffOn_parameterAmbientHamiltonian [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ E]
    {O : Set A} (hω : form.IsNondegenerate) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hH : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, Point)).prod I) 𝓘(ℝ) ∞
      (fun q : (P × Point) × M ↦ (D q.1.1).hamiltonian (q.1.2, q.2))) :
    ContDiffOn ℝ ∞ (parameterAmbientHamiltonian i normalize D) (univ ×ˢ O) := by
  let X (q : (P × Point) × M) : TangentBundle I M := ⟨q.2,
    form.hamiltonianVectorField (fun x ↦ (D q.1.1).hamiltonian (q.1.2, x)) q.2⟩
  let V : Set ((P × Point) × A) := univ ×ˢ O
  have hClock : ContMDiff 𝓘(ℝ, P × Point) (𝓘(ℝ, P).prod 𝓘(ℝ, Point)) ∞
      (id : P × Point → P × Point) := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hMap : ContMDiff (𝓘(ℝ, P × Point).prod I) ((𝓘(ℝ, P).prod 𝓘(ℝ, Point)).prod I) ∞
      (id : (P × Point) × M → (P × Point) × M) :=
    (hClock.comp contMDiff_fst).prodMk contMDiff_snd
  have hK : ContMDiff (𝓘(ℝ, P × Point).prod I) 𝓘(ℝ) ((∞ : ℕ∞ω) + 1)
      (Function.uncurry (fun (t : P × Point) (x : M) ↦ (D t.1).hamiltonian (t.2, x))) :=
    (hH.comp hMap).of_le (by simp)
  have hX : ContMDiff (𝓘(ℝ, P × Point).prod I) I.tangent ∞ X :=
    hω.contMDiff_hamiltonianVectorField_uncurry (J := 𝓘(ℝ, P × Point)) (n := ∞) (by simp) hK
  have ht : ContMDiffOn 𝓘(ℝ, (P × Point) × A) 𝓘(ℝ, P × Point) ∞
      (Prod.fst : (P × Point) × A → P × Point) V := contDiff_fst.contDiffOn.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, (P × Point) × A) 𝓘(ℝ, A) ∞
      (Prod.snd : (P × Point) × A → A) V := contDiff_snd.contDiffOn.contMDiffOn
  have hn := hN.comp hy (fun _ hz ↦ hz.2)
  have he := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hX.comp_contMDiffOn (ht.prodMk hn))
  refine he.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (form.hamiltonianVectorField
      (fun x ↦ (D q.1.1).hamiltonian (q.1.2, x)) (normalize q.2))).symm

end Ambient

section FiniteReadout

variable {E A X P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (readout : X × E → A) (clock : X → Point)

/-- Principal coefficient of a parameter-dependent native structure. -/
def parameterPrincipal (J : (P × Point) × A → A →L[ℝ] A)
    (p : P × (Jet(X) × E)) : E →L[ℝ] E :=
  let v := vertical readout (featureValue p.2)
  let d := sourceAmbient readout clock p.2
  (cobordismFixedBoundary_smoothLeftInverse v).comp ((J ((p.1, d.1), d.2)).comp v)

/-- The zeroth coefficient retains both source derivatives of the same tube. -/
def parameterZeroth (J : (P × Point) × A → A →L[ℝ] A)
    (XH : (P × Point) × A → A) (p : P × (Jet(X) × E)) : E :=
  let v := vertical readout (featureValue p.2)
  let d := sourceAmbient readout clock p.2
  cobordismFixedBoundary_smoothLeftInverse v
    (horizontal readout p.2 (1, 0) +
      J ((p.1, d.1), d.2) (horizontal readout p.2 (0, 1) - XH ((p.1, d.1), d.2)))

theorem contDiffOn_parameterCoefficients [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hr : ContDiff ℝ ∞ readout) (hc : ContDiff ℝ ∞ clock)
    {O : Set A} {J : (P × Point) × A → A →L[ℝ] A} {XH : (P × Point) × A → A}
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O)) (hX : ContDiffOn ℝ ∞ XH (univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (parameterPrincipal readout clock J) (univ ×ˢ domain readout O) ∧
      ContDiffOn ℝ ∞ (parameterZeroth readout clock J XH) (univ ×ˢ domain readout O) := by
  let V : Set (P × (Jet(X) × E)) := univ ×ˢ domain readout O
  let val (p : P × (Jet(X) × E)) := featureValue p.2
  have hv : ContDiff ℝ ∞ val := contDiff_snd.fst.fst.prodMk contDiff_snd.snd
  have hv' : ContDiff ℝ ∞ (fun p ↦ vertical readout (val p)) :=
    (contDiff_vertical readout hr).comp hv
  have hInv : ContDiffOn ℝ ∞ (fun p ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical readout (val p))) V :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hv'.contDiffOn
      (fun _ hp ↦ hp.2.1)
  have hsrc : ContDiff ℝ ∞ (fun p : P × (Jet(X) × E) ↦ sourceAmbient readout clock p.2) :=
    (hc.comp contDiff_snd.fst.fst).prodMk (hr.comp hv)
  have hFull : ContDiff ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      ((p.1, (sourceAmbient readout clock p.2).1), (sourceAmbient readout clock p.2).2)) :=
    (contDiff_fst.prodMk hsrc.fst).prodMk hsrc.snd
  have hJs : ContDiffOn ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      J ((p.1, (sourceAmbient readout clock p.2).1), (sourceAmbient readout clock p.2).2)) V :=
    hJ.comp hFull.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩)
  have hXs : ContDiffOn ℝ ∞ (fun p : P × (Jet(X) × E) ↦
      XH ((p.1, (sourceAmbient readout clock p.2).1), (sourceAmbient readout clock p.2).2)) V :=
    hX.comp hFull.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩)
  have hHor (e : Point) : ContDiff ℝ ∞ (fun p : P × (Jet(X) × E) ↦ horizontal readout p.2 e) :=
    (((contDiff_infty_iff_fderiv.1 hr).2.comp hv)).clm_apply
      ((contDiff_snd.fst.snd.clm_apply contDiff_const).prodMk contDiff_const)
  exact ⟨hInv.clm_comp (hJs.clm_comp hv'.contDiffOn),
    hInv.clm_apply ((hHor (1, 0)).contDiffOn.add
      (hJs.clm_apply ((hHor (0, 1)).contDiffOn.sub hXs)))⟩

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A retained finite readout and exact coefficient saturation identify both
coefficients of the original datum on every displacement in the same radius. -/
theorem parameterCoefficients_match_native
    (S : SpatialStripTube I (M := M) δ planes)
    (i : M → A) (normalize : A → M) {O : Set A}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hiO : MapsTo i univ O) (hleft : LeftInverse normalize i)
    (D : P → ContinuationData form) (χ : Point → X)
    (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip) (hr : ContDiff ℝ ∞ readout)
    (R : ℝ) (hc : ∀ z ∈ Floer.closedStrip, clock (χ z) = (continuationBoundedLength R z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      readout (χ z, x) = i (S.tube (z, x)))
    (a : P)
    (hCap : ∀ (z : Point) (x : M),
      (D a).hamiltonian ((continuationBoundedLength R z.1, z.2), x) = (D a).hamiltonian (z, x) ∧
      (D a).complexStructure.tangentEndomorphism ((continuationBoundedLength R z.1, z.2), x) =
        (D a).complexStructure.tangentEndomorphism (z, x))
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball 0 S.radius)
    (hI : Injective (vertical readout (χ z, x))) :
    let p := ((χ z, fderivWithin ℝ χ Floer.closedStrip z), x)
    parameterPrincipal readout clock (parameterAmbientStructure i normalize D) (a, p) =
        S.continuationPrincipalInFrame (D a) z x ∧
      parameterZeroth readout clock (parameterAmbientStructure i normalize D)
        (parameterAmbientHamiltonian i normalize D) (a, p) =
        S.continuationZerothResidualInFrame (D a) z x := by
  dsimp only
  let y := S.tube (z, x)
  let e := S.tube_frame z x hx
  let di : E →L[ℝ] A := mfderiv I 𝓘(ℝ, A) i y
  let z' : Point := (continuationBoundedLength R z.1, z.2)
  let J := (D a).complexStructure.tangentEndomorphism (z, y)
  let XH := form.hamiltonianVectorField (fun p ↦ (D a).hamiltonian (z, p)) y
  let p : Jet(X) × E := ((χ z, fderivWithin ℝ χ Floer.closedStrip z), x)
  let ag := parameterAmbientStructure i normalize D
  let af := parameterAmbientHamiltonian i normalize D
  have hzC := Ioo_subset_Icc_self hz
  have hsrc : sourceAmbient readout clock p = (z', i y) := by
    change (clock (χ z), readout (χ z, x)) = _
    rw [hc z hzC, hRead z hzC x hx]
  have hJ (v : TangentSpace I y) : ag ((a, z'), i y) (di v) = di (J v) := by
    calc
      _ = di ((D a).complexStructure.tangentEndomorphism (z', y) v) :=
        continuationSpatialAmbientStructure_apply_inclusion i normalize (D a).complexStructure
          hO hi hN hiO hleft z' y v
      _ = _ := congrArg di (DFunLike.congr_fun (hCap z y).2 v)
  have hXH : af ((a, z'), i y) = di XH := by
    have h : (fun p ↦ (D a).hamiltonian (z', p)) = fun p ↦ (D a).hamiltonian (z, p) :=
      funext fun p ↦ (hCap z p).1
    calc
      _ = di (form.hamiltonianVectorField (fun p ↦ (D a).hamiltonian (z', p)) y) :=
        continuationSpatialAmbientHamiltonian_apply_inclusion i normalize (D a).hamiltonian hleft z' y
      _ = _ := congrArg (fun k : M → ℝ ↦ di (form.hamiltonianVectorField k y)) h
  have hVrt (v : E) : vertical readout (χ z, x) v = di (e.symm v) :=
    vertical_matches_frame readout S i hi χ hr hRead hzC hx v
  have hInv (v : TangentSpace I y) :
      cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x)) (di v) = e v :=
    inverse_matches_frame readout S i hi χ hr hRead hzC hx hI v
  have hHor (v : Point) : horizontal readout p v =
      di (mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z v) :=
    horizontal_matches_frame readout S i hi χ hχ hr hRead hz hx v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx]
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (ag ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2)
        (vertical readout (χ z, x) v)) = e (J (e.symm v))
    rw [hsrc, hVrt, hJ, hInv]
  · simp only [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx]
    let dₛ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (1, 0)
    let dₜ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (0, 1)
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (horizontal readout p (1, 0) +
        ag ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2)
          (horizontal readout p (0, 1) -
            af ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2))) =
      e (dₛ + J (dₜ - XH))
    rw [hsrc, hHor, hHor, hXH, ← map_sub, hJ, ← map_add, hInv]

end FiniteReadout
end Coefficients

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "TargetOf(" e ")" => (Dart e → UnitSphere)
local notation "ModelOf(" e ")" => sphereProductModel (Dart e)
local notation "FibreOf(" e ")" => (Dart e → EuclideanSpace ℝ (Fin 2))
local notation "Parameter" => ℝ × HilbertParameters

variable {X A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {Dminus Dmiddle : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) Dminus Dmiddle)
  (Qr : CompactContinuationFamily (E := Edge) Dmiddle Dminus) (bf br : HilbertParameters)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(Edge)}
  (S : SpatialStripTube ModelOf(Edge) (M := TargetOf(Edge)) δ planes) (T₀ : ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Construct the joint finite coefficients of the literal compact relative
family from the retained readout of the supplied tube. The resulting four
proofs are exactly the G/F inputs of `compact_section_realizes`. Its separate
open-domain and proper-feature-space hypotheses remain the caller's retained
chart data. All displaced points use the original radius; the first-jet
background and weight are fixed. -/
theorem compact_coefficients_of_retained_readout
    (i : TargetOf(Edge) → A) (normalize : A → TargetOf(Edge)) {O : Set A}
    (hO : IsOpen O) (hi : ContMDiff ModelOf(Edge) 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) ModelOf(Edge) ∞ normalize O)
    (hiO : MapsTo i univ O) (hleft : LeftInverse normalize i)
    (readout : X × FibreOf(Edge) → A) (hr : ContDiff ℝ ∞ readout)
    (clock : X → Point) (hc : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (hClock : ∀ z ∈ Floer.closedStrip, clock (χ z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
      readout (χ z, x) = i (S.tube (z, x)))
    (background : Point →ᵇ Jet(X)) (U : Set Jet(X))
    (hBg : background ∈ boundedCompositionDomain U)
    (hJet : ∀ z ∈ Floer.closedStrip, background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hDomain : U ×ˢ ball (0 : FibreOf(Edge)) S.radius ⊆ domain readout O) :
    ∃ (G : Parameter × (Jet(X) × FibreOf(Edge)) → FibreOf(Edge) →L[ℝ] FibreOf(Edge))
      (F : Parameter × (Jet(X) × FibreOf(Edge)) → FibreOf(Edge)),
      ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Edge)) S.radius)) ∧
      ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Edge)) S.radius)) ∧
      (∀ p ∈ compactNeckNeighborhood T₀, ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
        G (p, background z, x) = S.continuationPrincipalInFrame
          (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z x) ∧
      (∀ p ∈ compactNeckNeighborhood T₀, ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
        F (p, background z, x) = S.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z x) := by
  let D : Parameter → ContinuationData (sphereProductForm (Dart Edge)) :=
    fun p ↦ selectedCompactRelativeData Qf Qr bf br p.1 p.2
  let J : (Parameter × Point) × A → A →L[ℝ] A :=
    Coefficients.parameterAmbientStructure i normalize D
  let XH : (Parameter × Point) × A → A :=
    Coefficients.parameterAmbientHamiltonian i normalize D
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O) :=
    Coefficients.contDiffOn_parameterAmbientStructure i normalize D hO hi hN
      (selectedCompactRelativeData_jointSmooth_structure Qf Qr bf br)
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ O) :=
    Coefficients.contDiffOn_parameterAmbientHamiltonian i normalize D
      (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate hi hN
      (selectedCompactRelativeData_jointSmooth_hamiltonian Qf Qr bf br)
  let G : Parameter × (Jet(X) × FibreOf(Edge)) → FibreOf(Edge) →L[ℝ] FibreOf(Edge) :=
    Coefficients.parameterPrincipal readout clock J
  let F : Parameter × (Jet(X) × FibreOf(Edge)) → FibreOf(Edge) :=
    Coefficients.parameterZeroth readout clock J XH
  obtain ⟨hG, hF⟩ := Coefficients.contDiffOn_parameterCoefficients readout clock hr hc hJ hXH
  have hCoeffs (p : Parameter) (hp : p ∈ compactNeckNeighborhood T₀)
      (z : Point) (hz : z ∈ openStrip) (x : FibreOf(Edge)) (hx : x ∈ ball 0 S.radius) :
      G (p, background z, x) = S.continuationPrincipalInFrame (D p) z x ∧
        F (p, background z, x) = S.continuationZerothResidualInFrame (D p) z x := by
    have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    have hI : Injective (vertical readout (χ z, x)) := by
      have hBgz : background z ∈ U :=
        hBg (show background z ∈ closure (range background) from
          subset_closure (mem_range_self z))
      have hProduct : (background z, x) ∈ U ×ˢ ball (0 : FibreOf(Edge)) S.radius :=
        ⟨hBgz, hx⟩
      have hDom : (background z, x) ∈ domain readout O := hDomain hProduct
      have h : Injective (vertical readout ((background z).1, x)) := hDom.1
      simpa only [hJet z hzC] using h
    have hTail : (D p).ExactOnStripData Dminus (sourceTails (|T₀| + 2)) :=
      compact_exact_local_tails Qf Qr bf br T₀ hp p.2
    have hCap (w : Point) (y : TargetOf(Edge)) :
        (D p).hamiltonian ((continuationBoundedLength (|T₀| + 2) w.1, w.2), y) =
            (D p).hamiltonian (w, y) ∧
          (D p).complexStructure.tangentEndomorphism
            ((continuationBoundedLength (|T₀| + 2) w.1, w.2), y) =
            (D p).complexStructure.tangentEndomorphism (w, y) :=
      (D p).coefficients_at_boundedLength
        (P := Dminus) (Q := Dminus) (R := |T₀| + 2) (by positivity)
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),
          fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),
          fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩ w y
    rw [hJet z hzC]
    exact Coefficients.parameterCoefficients_match_native readout clock S i normalize hO hi hN
      hiO hleft D χ hχ hr (|T₀| + 2) hClock hRead p hCap hz hx hI
  exact ⟨G, F, hG.mono (prod_mono subset_rfl hDomain),
    hF.mono (prod_mono subset_rfl hDomain),
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).1,
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).2⟩

end Compact
end JainFirst.Pairwise.NativeRelativeContinuationSection
