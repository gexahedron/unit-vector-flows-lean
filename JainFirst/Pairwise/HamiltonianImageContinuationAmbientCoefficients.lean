module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Ambient readout of independent continuation coefficients

For a fixed physical inclusion with an actual smooth left inverse, both
coefficients of the true length-and-time-dependent native equation have
smooth finite-dimensional ambient extensions. The extension is exact on
the actual included tangent vectors and is not an ordinary strip datum.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

section AmbientExtension

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (i : M → A) (normalize : A → M)

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Point" => (ℝ × ℝ)
local notation "SourceAmbient" => (Point × A)
local notation "Iₛ" => 𝓘(ℝ, Point)

variable (J : ContMDiffAlmostComplexStructureFamily I M Iₛ Point ⊤)

/-- The actual ambient extension, as a linear map in the physical tangent
coordinates on either side of the original structure. -/
def continuationSpatialAmbientStructure (q : SourceAmbient) : A →L[ℝ] A :=
  (mfderiv I Iₐ i (normalize q.2)).comp
    ((J.tangentEndomorphism (q.1, normalize q.2)).comp (mfderiv Iₐ I normalize q.2))

/-- Smoothness of the true ambient structure, with simultaneous dependence
on both source coordinates and the ambient position. -/
theorem contDiffOn_continuationSpatialAmbientStructure [FiniteDimensional ℝ A] {U : Set A}
    (hU : IsOpen U) (hi : ContMDiff I Iₐ ∞ i)
    (hN : ContMDiffOn Iₐ I ∞ normalize U) :
    ContDiffOn ℝ ∞ (continuationSpatialAmbientStructure i normalize J) (univ ×ˢ U) := by
  let S : Set SourceAmbient := univ ×ˢ U
  apply contDiffOn_clm_apply.2
  intro w
  let v (y : A) : TangentBundle Iₐ A := ⟨y, w⟩
  have hv : ContMDiff Iₐ (Iₐ).tangent ∞ v :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const Iₐ w ∞
  have hNw : ContMDiffOn Iₐ I.tangent ∞
      (fun y : A ↦ (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M)) U := by
    have hd := (hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
      hv.contMDiffOn (fun y hy ↦ hy)
    refine hd.congr fun y hy ↦ ?_
    change (⟨normalize y, mfderiv Iₐ I normalize y w⟩ : TangentBundle I M) =
      ⟨normalize y, mfderivWithin Iₐ I normalize U y w⟩
    rw [mfderivWithin_of_isOpen hU hy]
  have hp : MapsTo (Prod.snd : SourceAmbient → A) S U := fun _ hs ↦ hs.2
  have hproj : ContMDiffOn 𝓘(ℝ, SourceAmbient) Iₐ ∞ (Prod.snd : SourceAmbient → A) S :=
    contDiff_snd.contDiffOn.contMDiffOn
  have ht : ContMDiffOn 𝓘(ℝ, SourceAmbient) Iₛ ∞ (Prod.fst : SourceAmbient → Point) S :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, SourceAmbient) I ∞ (fun q : SourceAmbient ↦ normalize q.2) S :=
    hN.comp hproj hp
  have hJ := J.contMDiff_tangentEndomorphism.comp_contMDiffOn (ht.prodMk hx)
  have hV := hNw.comp hproj hp
  have hW := hJ.clm_bundle_apply hV
  have hOut := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hW
  apply hOut.contDiffOn.congr
  intro q hq
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (J.tangentEndomorphism (q.1, normalize q.2) (mfderiv Iₐ I normalize q.2 w))).symm

/-- On a physical tangent vector the ambient structure acts exactly as
the actual native family in the inclusion coordinates. -/
theorem continuationSpatialAmbientStructure_apply_inclusion {U : Set A} (hU : IsOpen U)
    (hi : ContMDiff I Iₐ ∞ i) (hN : ContMDiffOn Iₐ I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (t : Point) (x : M) (v : TangentSpace I x) :
    continuationSpatialAmbientStructure i normalize J (t, i x) (mfderiv I Iₐ i x v) =
      mfderiv I Iₐ i x (J.tangentEndomorphism (t, x) v) := by
  have hx := hdom (mem_univ x)
  have hNd := ((hN _ hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid := hi.mdifferentiableAt (x := x) (by simp)
  have hcomp := mfderiv_comp x hNd hid
  have hEq : normalize ∘ i = id := funext hleft
  rw [hEq, mfderiv_id] at hcomp
  have hD : (show E from mfderiv Iₐ I normalize (i x) (mfderiv I Iₐ i x v)) =
      (show E from v) := (DFunLike.congr_fun hcomp v).symm
  let L (p : M) (w : E) : A := mfderiv I Iₐ i p (J.tangentEndomorphism (t, p) w)
  change L (normalize (i x)) (mfderiv Iₐ I normalize (i x) (mfderiv I Iₐ i x v)) = L x v
  calc
    _ = L (normalize (i x)) (show E from v) := congrArg (L (normalize (i x))) hD
    _ = _ := congrArg (fun p ↦ L p (show E from v)) (hleft x)

end AmbientExtension


section HamiltonianExtension

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} (i : M → A) (normalize : A → M)

local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Point" => (ℝ × ℝ)
local notation "SourceAmbient" => (Point × A)
local notation "Iₛ" => 𝓘(ℝ, Point)

/-- The literal native Hamiltonian vector field of any genuine two-variable
Hamiltonian, read in the ambient physical coordinates. -/
def continuationSpatialAmbientHamiltonian (K : ContinuationHamiltonian I M) (q : SourceAmbient) : A :=
  let x := normalize q.2
  mfderiv I Iₐ i x (form.hamiltonianVectorField (fun p ↦ K (q.1,p)) x)

/-- On the included target this is precisely the included Hamiltonian vector
field of the original source slice, including any compact-core perturbation. -/
theorem continuationSpatialAmbientHamiltonian_apply_inclusion
    (K : ContinuationHamiltonian I M) (hleft : LeftInverse normalize i)
    (t : Point) (x : M) :
    continuationSpatialAmbientHamiltonian (form := form) i normalize K (t, i x) =
      mfderiv I Iₐ i x (form.hamiltonianVectorField (fun p ↦ K (t,p)) x) := by
  let L (y : M) : A := mfderiv I Iₐ i y (form.hamiltonianVectorField (fun p ↦ K (t,p)) y)
  exact congrArg L (hleft x)

/-- The correct ambient Hamiltonian vector field is jointly smooth in source
length, transverse time, and the displaced target. -/
theorem contDiffOn_continuationSpatialAmbientHamiltonian [FiniteDimensional ℝ E] {U : Set A}
    (hω : form.IsNondegenerate) (hi : ContMDiff I Iₐ ∞ i)
    (hN : ContMDiffOn Iₐ I ∞ normalize U) (K : ContinuationHamiltonian I M) :
    ContDiffOn ℝ ∞ (continuationSpatialAmbientHamiltonian (form := form) i normalize K) (univ ×ˢ U) := by
  let X (q : Point × M) : TangentBundle I M := ⟨q.2, form.hamiltonianVectorField (fun p ↦ K (q.1,p)) q.2⟩
  have hK : ContMDiff ((Iₛ).prod I) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry (fun t p ↦ K (t,p))) := K.contMDiff
  have hX : ContMDiff ((Iₛ).prod I) I.tangent ∞ X :=
    hω.contMDiff_hamiltonianVectorField_uncurry (J := Iₛ) (n := ∞) (by simp) hK
  let V : Set SourceAmbient := univ ×ˢ U
  have ht : ContMDiffOn 𝓘(ℝ, SourceAmbient) Iₛ ∞ (Prod.fst : SourceAmbient → Point) V :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, SourceAmbient) Iₐ ∞ (Prod.snd : SourceAmbient → A) V :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hn := hN.comp hy (fun _ hz ↦ hz.2)
  have he := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hX.comp_contMDiffOn (ht.prodMk hn))
  refine he.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (form.hamiltonianVectorField (fun p ↦ K (q.1,p)) (normalize q.2))).symm

end HamiltonianExtension

end JainFirst.Floer.V4
