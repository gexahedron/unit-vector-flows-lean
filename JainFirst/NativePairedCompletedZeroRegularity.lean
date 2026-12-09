module

public import JainFirst.Floer.V4.PairExistence.SpatialStripInteriorRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
public import JainFirst.Floer.V4.PairExistence.SpatialWeakBoundaryChain
public import JainFirst.Floer.V4.PairExistence.SpatialStripBoundarySource
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Native.SpatialRelativeWeakEquation
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryCoordinateEquation
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.Data

/-!
# Generic regularity of actual paired completed zeros

Based on the preserved uncompiled 2026-12-03 source draft by
semilinear_tail_jets for the R49 generic-completed-zero review. This canonical
version repairs elaboration against the current library; exact strict
verification is bound separately in the evidence. The geometric fields below
are finite actual formula data, not
unknown-solution smoothness, a supplied native strip, or zero/native equivalence.

The original continuous completed representative is bootstrapped in the
interior and at both literal embedded-brane edges.  Its original raw jet,
represented-core membership, and actual physical PDE are then conclusions.
No finite-energy conclusion is included in this module.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativePairedCompletedZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M}

/-- Actual ambient formulas used to read arbitrary native target charts.
The retraction is the original geometric retraction.  The two ambient fields
must agree with the true native structure and Hamiltonian vector field on the
literal embedded image; no replacement PDE or operator is permitted. -/
structure AmbientGeometry (D : StripData form) where
  inclusion : M → A
  inclusion_smooth : ContMDiff I 𝓘(ℝ, A) ∞ inclusion
  domain : Set A
  domain_open : IsOpen domain
  inclusion_mem : ∀ y : M, inclusion y ∈ domain
  normalize : A → M
  normalize_smooth : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize domain
  normalize_inclusion : ∀ y : M, normalize (inclusion y) = y
  ambientJ : ℝ × A → A →L[ℝ] A
  ambientJ_smooth : ContDiffOn ℝ ∞ ambientJ ((univ : Set ℝ) ×ˢ domain)
  ambientJ_inclusion : ∀ (t : ℝ) (y : M) (v : TangentSpace I y),
    ambientJ (t, inclusion y) (mfderiv I 𝓘(ℝ, A) inclusion y v) =
      mfderiv I 𝓘(ℝ, A) inclusion y
        (D.complexStructure.tangentEndomorphism (t, y) v)
  ambientX : ℝ × A → A
  ambientX_smooth : ContDiffOn ℝ ∞ ambientX ((univ : Set ℝ) ×ˢ domain)
  ambientX_inclusion : ∀ (t : ℝ) (y : M),
    ambientX (t, inclusion y) =
      mfderiv I 𝓘(ℝ, A) inclusion y
        (form.hamiltonianVectorField (fun z ↦ D.hamiltonian (t, z)) y)

section TargetCharts

variable {D : StripData form} (C : AmbientGeometry (A := A) D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ, V) M V ∞

def chartPrincipal (ψ : Chart) (q : ℝ × V) : V →L[ℝ] V :=
  (D.complexStructure.freeze q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2

def chartHamiltonian (ψ : Chart) (q : ℝ × V) : V :=
  mfderiv I 𝓘(ℝ, V) ψ (ψ.symm q.2)
    (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (q.1, y)) (ψ.symm q.2))

private def chartAmbientDomain (ψ : Chart) : Set A := C.domain ∩ C.normalize ⁻¹' ψ.source

private theorem chartAmbientDomain_open (ψ : Chart) : IsOpen (chartAmbientDomain C ψ) :=
  C.normalize_smooth.continuousOn.isOpen_inter_preimage C.domain_open ψ.open_source

private theorem inclusion_mem_chartAmbientDomain (ψ : Chart) {y : M} (hy : y ∈ ψ.source) :
    C.inclusion y ∈ chartAmbientDomain C ψ := by
  refine ⟨C.inclusion_mem y, ?_⟩
  change C.normalize (C.inclusion y) ∈ ψ.source
  simpa only [C.normalize_inclusion] using hy

private theorem chartAmbientRead_smooth (ψ : Chart) :
    ContDiffOn ℝ ∞ (ψ ∘ C.normalize) (chartAmbientDomain C ψ) :=
  (ψ.contMDiffOn.comp (C.normalize_smooth.mono inter_subset_left) (fun _ h ↦ h.2)).contDiffOn

private theorem chartAmbientWrite_smooth (ψ : Chart) :
    ContDiffOn ℝ ∞ (C.inclusion ∘ ψ.symm) ψ.target :=
  (C.inclusion_smooth.comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn

private theorem chartAmbientRead_derivative (ψ : Chart) {y : M} (hy : y ∈ ψ.source)
    (v : TangentSpace I y) :
    fderiv ℝ (ψ ∘ C.normalize) (C.inclusion y)
        (mfderiv I 𝓘(ℝ, A) C.inclusion y v) = mfderiv I 𝓘(ℝ, V) ψ y v := by
  have hdom := inclusion_mem_chartAmbientDomain C ψ hy
  have hd := (chartAmbientRead_smooth C ψ).differentiableOn (by simp) _ hdom
  have hu := (chartAmbientDomain_open C ψ).mem_nhds hdom
  have hi := C.inclusion_smooth.mdifferentiableAt (x := y) (by simp)
  have hc := mfderiv_comp y (hd.differentiableAt hu).mdifferentiableAt hi
  rw [mfderiv_eq_fderiv] at hc
  have heq : (ψ ∘ C.normalize) ∘ C.inclusion = ψ := by
    funext y
    simp only [Function.comp_apply, C.normalize_inclusion]
  rw [heq] at hc
  exact (DFunLike.congr_fun hc v).symm

private theorem chartAmbientWrite_derivative (ψ : Chart) {v : V} (hv : v ∈ ψ.target) (a : V) :
    fderiv ℝ (C.inclusion ∘ ψ.symm) v a =
      mfderiv I 𝓘(ℝ, A) C.inclusion (ψ.symm v) (mfderiv 𝓘(ℝ, V) I ψ.symm v a) := by
  have hs := ((ψ.symm.contMDiffOn v hv).contMDiffAt
    (ψ.open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hi := C.inclusion_smooth.mdifferentiableAt (x := ψ.symm v) (by simp)
  have h := mfderiv_comp v hi hs
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h a

include C in
/-- Joint smoothness follows from the actual finite ambient formulas and
their literal read/write derivatives; it is not an unknown-zero premise. -/
theorem chartPrincipal_smooth (ψ : Chart) :
    ContDiffOn ℝ ∞ (chartPrincipal (D := D) ψ) (univ ×ˢ ψ.target) := by
  let K : Set (ℝ × V) := univ ×ˢ ψ.target
  let y : V → A := C.inclusion ∘ ψ.symm
  have hy := chartAmbientWrite_smooth C ψ
  have hRead := (chartAmbientRead_smooth C ψ).fderiv_of_isOpen
    (chartAmbientDomain_open C ψ) (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)
  have hWrite := hy.fderiv_of_isOpen ψ.open_target
    (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)
  have hm : MapsTo y ψ.target (chartAmbientDomain C ψ) :=
    fun v hv ↦ inclusion_mem_chartAmbientDomain C ψ (ψ.map_target hv)
  have hp : MapsTo (Prod.snd : ℝ × V → V) K ψ.target := fun _ h ↦ h.2
  have hl := (hRead.comp hy hm).comp contDiff_snd.contDiffOn hp
  have hr := hWrite.comp contDiff_snd.contDiffOn hp
  have hproj : ContDiffOn ℝ ∞ (fun q : ℝ × V ↦ (q.1, y q.2)) K :=
    contDiff_fst.contDiffOn.prodMk (hy.comp contDiff_snd.contDiffOn hp)
  have hj := C.ambientJ_smooth.comp hproj (fun q hq ↦
    ⟨mem_univ _, C.inclusion_mem (ψ.symm q.2)⟩)
  refine (hl.clm_comp (hj.clm_comp hr)).congr ?_
  intro q hq
  apply ContinuousLinearMap.ext
  intro a
  let x := ψ.symm q.2
  let v : TangentSpace I x := mfderiv 𝓘(ℝ, V) I ψ.symm q.2 a
  have hleft : chartPrincipal (D := D) ψ q a = mfderiv I 𝓘(ℝ, V) ψ x
      (D.complexStructure.tangentEndomorphism (q.1, x) v) := by
    rw [chartPrincipal, ContMDiffAlmostComplexStructure.chartPushforward_apply]
    exact congrArg (mfderiv I 𝓘(ℝ, V) ψ x) (D.complexStructure.freeze_apply q.1 x v)
  change @Eq V (chartPrincipal (D := D) ψ q a)
    (fderiv ℝ (ψ ∘ C.normalize) (C.inclusion x)
      (C.ambientJ (q.1, C.inclusion x)
        (fderiv ℝ (C.inclusion ∘ ψ.symm) q.2 a)))
  rw [chartAmbientWrite_derivative C ψ hq.2, C.ambientJ_inclusion]
  have hread : @Eq V
      (fderiv ℝ (ψ ∘ C.normalize) (C.inclusion x)
        (mfderiv I 𝓘(ℝ, A) C.inclusion x
          (D.complexStructure.tangentEndomorphism (q.1, x) v)))
      (mfderiv I 𝓘(ℝ, V) ψ x
        (D.complexStructure.tangentEndomorphism (q.1, x) v)) :=
    chartAmbientRead_derivative C ψ (ψ.map_target hq.2)
      (D.complexStructure.tangentEndomorphism (q.1, x) v)
  exact hleft.trans hread.symm

include C in
theorem chartHamiltonian_smooth (ψ : Chart) :
    ContDiffOn ℝ ∞ (chartHamiltonian (D := D) ψ) (univ ×ˢ ψ.target) := by
  let y : V → A := C.inclusion ∘ ψ.symm
  have hy := chartAmbientWrite_smooth C ψ
  have hRead := (chartAmbientRead_smooth C ψ).fderiv_of_isOpen
    (chartAmbientDomain_open C ψ) (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)
  have hm : MapsTo y ψ.target (chartAmbientDomain C ψ) :=
    fun v hv ↦ inclusion_mem_chartAmbientDomain C ψ (ψ.map_target hv)
  have hp : MapsTo (Prod.snd : ℝ × V → V) (univ ×ˢ ψ.target) ψ.target := fun _ h ↦ h.2
  have hl := (hRead.comp hy hm).comp contDiff_snd.contDiffOn hp
  have hproj : ContDiffOn ℝ ∞ (fun q : ℝ × V ↦ (q.1, y q.2)) (univ ×ˢ ψ.target) :=
    contDiff_fst.contDiffOn.prodMk (hy.comp contDiff_snd.contDiffOn hp)
  have hx := C.ambientX_smooth.comp hproj (fun q _ ↦
    ⟨mem_univ _, C.inclusion_mem (ψ.symm q.2)⟩)
  refine (hl.clm_apply hx).congr ?_
  intro q hq
  change @Eq V (chartHamiltonian (D := D) ψ q)
    (fderiv ℝ (ψ ∘ C.normalize) (C.inclusion (ψ.symm q.2))
      (C.ambientX (q.1, C.inclusion (ψ.symm q.2))))
  rw [C.ambientX_inclusion]
  have hread : @Eq V
      (fderiv ℝ (ψ ∘ C.normalize) (C.inclusion (ψ.symm q.2))
        (mfderiv I 𝓘(ℝ, A) C.inclusion (ψ.symm q.2)
          (form.hamiltonianVectorField (fun z ↦ D.hamiltonian (q.1, z)) (ψ.symm q.2))))
      (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm q.2)
        (form.hamiltonianVectorField (fun z ↦ D.hamiltonian (q.1, z)) (ψ.symm q.2))) :=
    chartAmbientRead_derivative C ψ (ψ.map_target hq.2)
      (form.hamiltonianVectorField (fun z ↦ D.hamiltonian (q.1, z)) (ψ.symm q.2))
  exact hread.symm

theorem chartPrincipal_square (ψ : Chart) (q : ℝ × V) (hq : q.2 ∈ ψ.target) :
    chartPrincipal (D := D) ψ q * chartPrincipal (D := D) ψ q = -1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (D.complexStructure.freeze q.1).chartPushforward_apply_chartPushforward_apply
    ψ.toOpenPartialHomeomorph hq (ψ.mdifferentiableAt (by simp) (ψ.map_target hq))
    (ψ.symm.mdifferentiableAt (by simp) hq) v

def boundaryPrincipal (ψ : Chart) (side : Bool) (z : ℂ) (v : V) : V →L[ℝ] V :=
  chartPrincipal (D := D) ψ ((stripBoundaryPoint side z).2, v)

def boundaryRHS (ψ : Chart) (side : Bool) (z : ℂ) (v : V) : V :=
  stripBoundarySign side • boundaryPrincipal (D := D) ψ side z v
    (chartHamiltonian (D := D) ψ ((stripBoundaryPoint side z).2, v))

include C in
theorem boundaryPrincipal_smooth (ψ : Chart) (side : Bool) :
    ContDiffOn ℝ ∞ (fun q : ℂ × V ↦ boundaryPrincipal (D := D) ψ side q.1 q.2)
      (univ ×ˢ ψ.target) :=
  (chartPrincipal_smooth C ψ).comp
    (((contDiff_snd.comp ((contDiff_stripBoundaryPoint side).comp contDiff_fst)).prodMk
      contDiff_snd).contDiffOn) (fun _ h ↦ ⟨mem_univ _, h.2⟩)

include C in
theorem boundaryRHS_smooth (ψ : Chart) (side : Bool) :
    ContDiffOn ℝ ∞ (fun q : ℂ × V ↦ boundaryRHS (D := D) ψ side q.1 q.2)
      (univ ×ˢ ψ.target) := by
  let q : ℂ × V → ℝ × V := fun z ↦ ((stripBoundaryPoint side z.1).2, z.2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_snd.comp ((contDiff_stripBoundaryPoint side).comp contDiff_fst)).prodMk contDiff_snd
  have hm : MapsTo q ((univ : Set ℂ) ×ˢ ψ.target) (univ ×ˢ ψ.target) := fun _ h ↦ ⟨mem_univ _, h.2⟩
  exact contDiffOn_const.smul
    (((chartPrincipal_smooth C ψ).clm_apply (chartHamiltonian_smooth C ψ)).comp hq.contDiffOn hm)

end TargetCharts

section WeakTransport

variable {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pairPrincipal_square (w : Point) (x : E) (hx : x ∈ ball 0 S.radius) :
    S.pairPrincipalInFrame D w x * S.pairPrincipalInFrame D w x = -1 := by
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  let e := S.tube_frame w x hx
  have hJ : ∀ a : TangentSpace I (S.tube (w, x)),
      D.complexStructure.tangentEndomorphism (w.2, S.tube (w, x))
        (D.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) a) = -a :=
    D.complexStructure.tangentEndomorphism_apply_apply _
  change e (D.complexStructure.tangentEndomorphism _
    (e.symm (e (D.complexStructure.tangentEndomorphism _ (e.symm v))))) = -v
  rw [e.symm_apply_apply, hJ, map_neg, e.apply_symm_apply]

/-- Covariance is derived from the actual paired tube coefficients, in all
fibre directions and for either real source orientation. -/
theorem chartEquation
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (w : Point) (hw : w ∈ openStrip) (x : E) (hx : x ∈ ball 0 S.radius)
    (hy : S.tube (w, x) ∈ ψ.source) (k : ℝ) (a b : E)
    (he : a + S.pairPrincipalInFrame D w x b = k • -S.pairZerothResidualInFrame D w x) :
    fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((1, 0) : Point), a) +
      chartPrincipal (D := D) ψ (w.2, ψ (S.tube (w, x)))
        (fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((0, 1) : Point), b)) =
      k • chartPrincipal (D := D) ψ (w.2, ψ (S.tube (w, x)))
        (chartHamiltonian (D := D) ψ (w.2, ψ (S.tube (w, x)))) := by
  let y := S.tube (w, x)
  let e := S.tube_frame w x hx
  let J := D.complexStructure.tangentEndomorphism (w.2, y)
  let L : TangentSpace I y →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ y
  let J' := chartPrincipal (D := D) ψ (w.2, ψ y)
  let ds := mfderiv 𝓘(ℝ, Point) I (fun z ↦ S.tube (z, x)) w (1, 0)
  let dt := mfderiv 𝓘(ℝ, Point) I (fun z ↦ S.tube (z, x)) w (0, 1)
  let X := form.hamiltonianVectorField (fun z ↦ D.hamiltonian (w.2, z)) y
  simp only [SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.pairZerothResidualInFrame,
    dite_eq_left hx, ContinuousLinearMap.comp_apply] at he
  have he' : a + e (J (e.symm b)) = k • -e (ds + J (dt - X)) := he
  have hv : e.symm a + J (e.symm b) = k • -(ds + J (dt - X)) := by
    have h := congrArg e.symm he'
    simpa only [map_add, map_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply] using h
  have hn : k • ds + e.symm a + J (k • dt + e.symm b) = k • J X := by
    calc
      _ = (e.symm a + J (e.symm b)) + (k • ds + k • J dt) := by rw [map_add, map_smul]; abel
      _ = _ := by rw [hv]; simp only [map_sub, smul_neg, smul_add, smul_sub]; abel
  have htransfer (v : TangentSpace I y) : L (J v) = J' (L v) := by
    have h := (D.complexStructure.freeze w.2).mfderiv_comp_toEndomorphism
      ψ.toOpenPartialHomeomorph hy (ψ.mdifferentiableAt (by simp) hy)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy))
    exact (congrArg L (D.complexStructure.freeze_apply w.2 y v)).symm.trans
      (DFunLike.congr_fun h v)
  have hX : chartHamiltonian (D := D) ψ (w.2, ψ y) = L X := by
    unfold chartHamiltonian
    change @Eq V
      (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm.toPartialEquiv (ψ.toPartialEquiv y))
        (form.hamiltonianVectorField (fun z ↦ D.hamiltonian (w.2, z))
          (ψ.symm.toPartialEquiv (ψ.toPartialEquiv y)))) (L X)
    have hpre : ψ.symm.toPartialEquiv (ψ.toPartialEquiv y) = y := ψ.left_inv hy
    rw [hpre]
    rfl
  rw [S.fderiv_targetChart_tube ψ w hw x hx hy k (1, 0) a,
    S.fderiv_targetChart_tube ψ w hw x hx hy k (0, 1) b]
  change L (k • ds + e.symm a) + J' (L (k • dt + e.symm b)) =
    k • J' (chartHamiltonian (D := D) ψ (w.2, ψ y))
  rw [hX, ← htransfer, ← htransfer, ← map_add, hn, map_smul]

end WeakTransport

section BoundaryTransport

variable {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The retained radius may be smaller than the original tube radius.
Only coefficients on this actual fibre neighbourhood are identified. -/
theorem weak_boundaryChart
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.radius)
    (hcoeff : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) r,
      principal w x = S.pairPrincipalInFrame D w x ∧
        lower w x = S.pairZerothResidualInFrame D w x)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsmall : ‖S.fullBoundedValue b‖ < r)
    (side : Bool) (Ω : Opens ℂ)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hΩ : (Ω : Set ℂ) ⊆ {z : ℂ | z.im < 1})
    (hSource : ∀ z ∈ (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im},
      stripMap (S.map b) (stripBoundaryPoint side z) ∈ ψ.source)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im))) :
    IsWeakCauchyRiemannOn 4 ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})
      (boundaryPrincipal (D := D) ψ side) (boundaryRHS (D := D) ψ side)
      (fun z ↦ ψ (stripMap (S.map b) (stripBoundaryPoint side z))) := by
  have _hr := hr
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let α := stripBoundaryPoint side
  let k := stripBoundarySign side
  let ξ : ℂ → E := fun z ↦ S.fullBoundedValue b (α z)
  let q : ℂ × E → Point × E := fun w ↦ (α w.1, w.2)
  let g : ℂ × E → V := fun w ↦ ψ (S.tube (q w))
  let U : Set (ℂ × E) := {z : ℂ | z.im < 1} ×ˢ ball 0 r
  let O : Set (ℂ × E) := U ∩ (S.tube ∘ q) ⁻¹' ψ.source
  let Oplus : Set (ℂ × E) := O ∩ {w | 0 ≤ w.1.im}
  have hqc : ContDiff ℝ ∞ q :=
    ((contDiff_stripBoundaryPoint side).comp contDiff_fst).prodMk contDiff_snd
  have hU : IsOpen U := (isOpen_lt Complex.continuous_im continuous_const).prod isOpen_ball
  have hUq : MapsTo q U ((univ : Set Point) ×ˢ ball (0 : E) S.radius) :=
    fun _ hw ↦ ⟨mem_univ _, (ball_subset_ball hrS) hw.2⟩
  have hO : IsOpen O :=
    (S.continuousOn_tube_ball.comp hqc.continuous.continuousOn hUq).isOpen_inter_preimage
      hU ψ.open_source
  have hOq : MapsTo q Oplus (closedStrip ×ˢ ball (0 : E) S.radius) := by
    intro w hw
    exact ⟨stripBoundaryPoint_closed side w.1 hw.2 hw.1.1.1.le,
      (ball_subset_ball hrS) hw.1.1.2⟩
  have hSourceq : MapsTo (S.tube ∘ q) Oplus ψ.source := fun _ hw ↦ hw.1.2
  have hg : ContDiffOn ℝ ∞ g Oplus :=
    (ψ.contMDiffOn.comp (S.tube_smooth.comp hqc.contDiffOn.contMDiffOn hOq) hSourceq).contDiffOn
  have hwclosed (z : ℂ) (hz : z ∈ H) : α z ∈ closedStrip :=
    stripBoundaryPoint_closed side z hz.2 (hΩ hz.1).le
  have hx (z : ℂ) : ξ z ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm (α z)).trans_lt hsmall
  have hxS (z : ℂ) : ξ z ∈ ball (0 : E) S.radius := (ball_subset_ball hrS) (hx z)
  have hsame (z : ℂ) (hz : z ∈ H) : stripMap (S.map b) (α z) = S.tube (α z, ξ z) :=
    S.stripMap_eq_tube_fullBoundedValue hb (hwclosed z hz)
  have hy (z : ℂ) (hz : z ∈ H) : S.tube (α z, ξ z) ∈ ψ.source :=
    hsame z hz ▸ hSource z hz
  have hgraph : ∀ z ∈ H, (z, ξ z) ∈ O := fun z hz ↦ ⟨⟨hΩ hz.1, hx z⟩, hy z hz⟩
  have hsub : H ⊆ complexClosedStrip := fun z hz ↦ ⟨hz.2, (hΩ hz.1).le⟩
  have h := (isWeakCauchyRiemannOn_stripBoundaryMap side hWeak).mono hsub
  have hPush := isWeakCauchyRiemannOn_comp_graph_halfPlane
    (Ω := Ω) (p := 4) (g := g) (W := O)
    (J' := boundaryPrincipal (D := D) ψ side) (η' := boundaryRHS (D := D) ψ side)
    (by norm_num) h hO (hg.of_le (by simp)) hgraph
  refine (hPush ?_).congr ?_
  · intro z hz a c hEq
    have hzH : z ∈ H := interior_subset hz
    have hzim : 0 < z.im := ((interior_inter_setOf_im_nonneg Ω.isOpen).subset hz).2
    let w := α z
    let x := ξ z
    have hw : w ∈ openStrip := stripBoundaryPoint_open side z hzim (hΩ hzH.1)
    have hd₁ : fderiv ℝ g (z, x) (1, a) =
        fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((1, 0) : Point), a) := by
      simpa only [Complex.one_re, Complex.one_im] using
        S.fderiv_targetChart_tube_boundaryPoint ψ side z hw x (hxS z) (hy z hzH) 1 a
    have hd₂ : fderiv ℝ g (z, x) (Complex.I, c) =
        fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((0, 1) : Point), c) := by
      simpa only [Complex.I_re, Complex.I_im] using
        S.fderiv_targetChart_tube_boundaryPoint ψ side z hw x (hxS z) (hy z hzH) Complex.I c
    have hEq' : a + S.pairPrincipalInFrame D w x c = k • -S.pairZerothResidualInFrame D w x := by
      change a + principal w x c = k • -lower w x at hEq
      rw [(hcoeff w hw x (hx z)).1, (hcoeff w hw x (hx z)).2] at hEq
      exact hEq
    change fderiv ℝ g (z, x) (1, a) +
      boundaryPrincipal (D := D) ψ side z (g (z, x)) (fderiv ℝ g (z, x) (Complex.I, c)) = _
    rw [hd₁, hd₂]
    exact chartEquation S ψ w hw x (hxS z) (hy z hzH) k a c hEq'
  · intro z hz
    exact congrArg ψ (hsame z hz).symm

end BoundaryTransport

section AdaptedCharts

variable [I.Boundaryless]
  {B HN N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace HN] {IB : ModelWithCorners ℝ B HN} [IB.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IB ∞ N]
  {D : StripData form}

/-- Generic actual Lagrangian embeddings admit the same adapted charts used
by the trine bridge.  The chosen physical boundary time is frozen only for
the chart normalization; the equation remains time dependent. -/
theorem exists_boundary_adaptedChart
    (hσ : form.IsNondegenerate) (j : SmoothEmbedding IB I ∞ N M)
    (hLag : hσ.IsLagrangianEmbedding IB (j : N → M))
    (hdim : 2 * Module.finrank ℝ B = Module.finrank ℝ E)
    (t : ℝ) (y : M) (hy : y ∈ range j) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, B × B) M (B × B) ∞,
      y ∈ ψ.source ∧ IsAdaptedChart (D.complexStructure.freeze t) (range j)
        ψ.toOpenPartialHomeomorph := by
  let J := D.complexStructure.freeze t
  have hTR : IsTotallyRealEmbedding IB I ∞ J.almostComplexStructureAt (j : N → M) := by
    apply hLag.isTotallyRealEmbedding_of_finrank hdim
    intro x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    have hF : (J.toEndomorphism (j x)).toLinearMap v =
        D.complexStructure.tangentEndomorphism (t, j x) v :=
      D.complexStructure.freeze_apply t (j x) v
    change (0 : ℝ) < form.eval₂ (j x) v ((J.toEndomorphism (j x)).toLinearMap v)
    rw [hF]
    exact D.tame t (j x) v hv
  obtain ⟨x, hx⟩ := hy
  obtain ⟨ψ, e, he, ht, hinv, hmem, hsrc, had⟩ := hTR.exists_adaptedChart (by simp) (by simp) x
  let c : PartialDiffeomorph I 𝓘(ℝ, B × B) M (B × B) ∞ :=
    { ψ with contMDiffOn_toFun := had.contMDiffOn
             contMDiffOn_invFun := had.contMDiffOn_symm }
  exact ⟨c, hx ▸ hmem, had⟩

end AdaptedCharts

section Bootstrap

variable {D : StripData form} (C : AmbientGeometry (A := A) D)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
  (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.radius)
  (hcoeff : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) r,
    principal w x = S.pairPrincipalInFrame D w x ∧ lower w x = S.pairZerothResidualInFrame D w x)
  (b : StripW1p δ planes 4) (hb : b ∈ S.region) (hsmall : ‖S.fullBoundedValue b‖ < r)
  (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
    (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
    (fun z ↦ S.fullBoundedValue b (z.re, z.im)))

include hsmall in
private theorem value_mem_retained_ball (w : Point) : S.fullBoundedValue b w ∈ ball (0 : E) r := by
  rw [mem_ball_zero_iff]
  exact ((S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hsmall

include hrS hcoeff hb hsmall hWeak in
/-- Interior regularity is concluded for the actual value and actual tube
map.  Smoothness of the coefficients concerns the given geometric formulas. -/
theorem weak_smooth_interior
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r)) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let W : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 r
  let q : ℂ × E → Point × E := fun z ↦ (e z.1, z.2)
  have hq : ContDiff ℝ ∞ q := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hqmap : MapsTo q W (closedStrip ×ˢ ball (0 : E) r) :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.fullBoundedValue b (e z)) ∈ W :=
    fun z hz ↦ ⟨hz, value_mem_retained_ball S r b hsmall (e z)⟩
  have hsquare : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      principal (e z) (S.fullBoundedValue b (e z)) *
        principal (e z) (S.fullBoundedValue b (e z)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [(hcoeff (e z) hz _ (value_mem_retained_ball S r b hsmall (e z))).1]
    exact pairPrincipal_square S (e z) _
      ((ball_subset_ball hrS) (value_mem_retained_ball S r b hsmall (e z)))
  have hsub : (Ω : Set ℂ) ⊆ complexClosedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ S.fullBoundedValue b (e z)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := W)
      (J := fun z x ↦ principal (e z) x) (η := fun z x ↦ -lower (e z) x)
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hprincipal.comp hq.contDiffOn hqmap)
      (hlower.comp hq.contDiffOn hqmap).neg hgraph hsquare (hWeak.mono hsub)
  have hback : MapsTo e.symm openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have hv := hc.comp e.symm.contDiff.contDiffOn hback
  have hvalue : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) openStrip := by
    simpa only [Function.comp_def, e.apply_symm_apply] using hv
  refine ⟨hvalue, ?_⟩
  have hp := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hvalue).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) openStrip
      (closedStrip ×ˢ ball (0 : E) S.radius) from
      fun w hw ↦ ⟨Ioo_subset_Icc_self hw, (ball_subset_ball hrS)
        (value_mem_retained_ball S r b hsmall w)⟩)
  exact hp.congr fun w hw ↦ S.stripMap_eq_tube_fullBoundedValue hb (Ioo_subset_Icc_self hw)

variable [I.Boundaryless]
  {B HN N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace HN] {IB : ModelWithCorners ℝ B HN} [IB.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IB ∞ N]

include C principal lower r hr hrS hcoeff hb hsmall hWeak in
/-- Actual weak zeros are physically smooth at either literal embedded-brane
edge.  The side is a parameter, so the upper edge is not left as a symmetry
or extension assumption. -/
theorem weak_physical_smooth_at_boundary
    (hσ : form.IsNondegenerate) (j : SmoothEmbedding IB I ∞ N M)
    (hLag : hσ.IsLagrangianEmbedding IB (j : N → M))
    (hdim : 2 * Module.finrank ℝ B = Module.finrank ℝ E)
    (side : Bool)
    (hsupport : ∀ s : ℝ, stripMap (S.map b) (s, stripBoundaryTime side) ∈ range j)
    (s : ℝ) :
    ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip
      (s, stripBoundaryTime side) := by
  let w₀ : Point := (s, stripBoundaryTime side)
  let y₀ := stripMap (S.map b) w₀
  obtain ⟨ψ, hsrc₀, had⟩ := exists_boundary_adaptedChart (D := D)
    hσ j hLag hdim (stripBoundaryTime side) y₀ (hsupport s)
  let f : ℂ → M := fun z ↦ stripMap (S.map b) (stripBoundaryPoint side z)
  let g : ℂ → B × B := ψ ∘ f
  have hf : Continuous f :=
    (SpatialStripTube.continuous_stripMap (S.map b)).comp (contDiff_stripBoundaryPoint side).continuous
  let Ω : Opens ℂ := ⟨{z | z.im < 1} ∩ f ⁻¹' ψ.source,
    (isOpen_lt Complex.continuous_im continuous_const).inter (ψ.open_source.preimage hf)⟩
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let U : Set (ℂ × (B × B)) := univ ×ˢ ψ.target
  have hSource (z : ℂ) (hz : z ∈ H) : f z ∈ ψ.source := hz.1.2
  have hTarget (z : ℂ) (hz : z ∈ H) : g z ∈ ψ.target := ψ.map_source (hSource z hz)
  have hweak := weak_boundaryChart S principal lower r hr hrS hcoeff b hb hsmall side Ω ψ
    (fun _ hz ↦ hz.1) hSource hWeak
  have htrace (a : ℝ) (ha : (a : ℂ) ∈ Ω) : (g a).2 = 0 := by
    have haH : (a : ℂ) ∈ H := ⟨ha, by simp⟩
    have hbrane : f a ∈ range j := by
      change stripMap (S.map b) (stripBoundaryPoint side (a : ℂ)) ∈ range j
      rw [stripBoundaryPoint_ofReal]
      exact hsupport (stripBoundarySign side * a)
    exact (had.isImage (hSource a haH)).2 hbrane
  have hstd (a : ℝ) (ha : (a : ℂ) ∈ Ω) :
      boundaryPrincipal (D := D) ψ side a (g a) =
        (-ContinuousLinearMap.snd ℝ B B).prod (ContinuousLinearMap.fst ℝ B B) := by
    have haH : (a : ℂ) ∈ H := ⟨ha, by simp⟩
    rw [boundaryPrincipal, stripBoundaryPoint_ofReal]
    exact had.chartPushforward_of_snd_eq_zero (g a) (hTarget a haH) (htrace a ha)
  have hsq : ∀ᵐ z ∂volume.restrict H,
      boundaryPrincipal (D := D) ψ side z (g z) *
        boundaryPrincipal (D := D) ψ side z (g z) = -1 :=
    ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet)
      (fun z hz ↦ chartPrincipal_square ψ ((stripBoundaryPoint side z).2, g z) (hTarget z hz))
  have hg : ContDiffOn ℝ ∞ g H :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod (Ω := Ω) (W := U)
      (isOpen_univ.prod ψ.open_target)
      ((boundaryPrincipal_smooth C ψ side).mono inter_subset_left)
      ((boundaryRHS_smooth C ψ side).mono inter_subset_left)
      (fun z hz ↦ ⟨mem_univ _, hTarget z hz⟩) hsq htrace hstd hweak
  have hphysical : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f H :=
    (ψ.symm.contMDiffOn.comp hg.contMDiffOn hTarget).congr
      (fun z hz ↦ (ψ.left_inv (hSource z hz)).symm)
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let β : Point → ℂ := stripBoundaryComplexMap side ∘ e.symm
  have hβ : ContDiff ℝ ∞ β := (contDiff_stripBoundaryComplexMap side).comp e.symm.contDiff
  have hleft (p : Point) : stripBoundaryPoint side (β p) = p := by
    change e (stripBoundaryComplexMap side (stripBoundaryComplexMap side (e.symm p))) = p
    rw [stripBoundaryComplexMap_involutive, e.apply_symm_apply]
  have hright (z : ℂ) : β (stripBoundaryPoint side z) = z := by
    change stripBoundaryComplexMap side (e.symm (e (stripBoundaryComplexMap side z))) = z
    rw [e.symm_apply_apply, stripBoundaryComplexMap_involutive]
  have hβstrip (w : Point) (hw : w ∈ closedStrip) : β w ∈ complexClosedStrip := by
    apply stripBoundaryComplexMap_mapsTo side
    change e (e.symm w) ∈ closedStrip
    simpa only [e.apply_symm_apply] using hw
  let z₀ : ℂ := (stripBoundarySign side * s : ℝ)
  have hz₀ : stripBoundaryPoint side z₀ = w₀ := by
    dsimp only [z₀, w₀]
    rw [stripBoundaryPoint_ofReal]
    cases side <;> simp [stripBoundarySign]
  have hβ₀ : β w₀ = z₀ := hz₀ ▸ hright z₀
  have hβmem : β w₀ ∈ Ω := by
    rw [hβ₀]
    refine ⟨by simp [z₀], ?_⟩
    change stripMap (S.map b) (stripBoundaryPoint side z₀) ∈ ψ.source
    rwa [hz₀]
  let N : Set Point := β ⁻¹' (Ω : Set ℂ)
  have hN : IsOpen N := Ω.isOpen.preimage hβ.continuous
  have hw₀ : w₀ ∈ closedStrip := by cases side <;> simp [w₀, stripBoundaryTime, closedStrip]
  have hβmap : MapsTo β (N ∩ closedStrip) H := fun w hw ↦ ⟨hw.1, (hβstrip w hw.2).1⟩
  have hmap : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) (N ∩ closedStrip) :=
    (hphysical.comp hβ.contDiffOn.contMDiffOn hβmap).congr
      (fun w _ ↦ congrArg (stripMap (S.map b)) (hleft w).symm)
  exact (hmap w₀ ⟨hβmem, hw₀⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hβmem)) self_mem_nhdsWithin)

end Bootstrap

section Readout

variable {D : StripData form} (C : AmbientGeometry (A := A) D)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes) (b : StripW1p δ planes 4)
  (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Literal finite physical readout of the very same continuous completed
value.  The vertical left inverse is geometric first-order data, not a
regularity or native-solution premise. -/
structure PhysicalReadout where
  feature : Point → Z
  feature_smooth : ContDiffOn ℝ ∞ feature closedStrip
  formula : Z × E → A
  formula_smooth : ContDiff ℝ ∞ formula
  readback : EqOn (C.inclusion ∘ stripMap (S.map b))
    (fun w ↦ formula (feature w, S.fullBoundedValue b w)) closedStrip
  inverse : ∀ w ∈ closedStrip, ∃ R : A →L[ℝ] E, ∀ v : E,
    R (fderiv ℝ formula (feature w, S.fullBoundedValue b w) (0, v)) = v

variable {Z}

theorem coordinate_smooth_of_physical
    (Q : PhysicalReadout C S b Z) {w : Point} (hw : w ∈ closedStrip)
    (hphysical : ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip w) :
    ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip w := by
  have hy : ContDiffWithinAt ℝ ∞ (C.inclusion ∘ stripMap (S.map b)) closedStrip w :=
    (C.inclusion_smooth.contMDiffAt.comp_contMDiffWithinAt w hphysical).contDiffWithinAt
  obtain ⟨R, hR⟩ := Q.inverse w hw
  exact contDiffWithinAt_of_parametricImage Q.formula_smooth hw
    (Q.feature_smooth w hw) (S.fullBoundedValue b).continuous.continuousWithinAt
    hy Q.readback R hR

end Readout

section ClassicalEquation

variable {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)

/-- Once regularity has been proved, the original weak equation becomes
the literal pointwise coordinate equation.  The weak/classical derivative
comparison is supplied by the existing maintained weak CR interface. -/
theorem weak_classicalEquation
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ)
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r))
    (b : StripW1p δ planes 4) (hsmall : ‖S.fullBoundedValue b‖ < r)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im))) :
    ∀ w ∈ openStrip,
      fderiv ℝ (S.fullBoundedValue b : Point → E) w (1, 0) +
        principal w (S.fullBoundedValue b w)
          (fderiv ℝ (S.fullBoundedValue b : Point → E) w (0, 1)) +
        lower w (S.fullBoundedValue b w) = 0 := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let ξ : Point → E := S.fullBoundedValue b
  let f : ℂ → E := fun z ↦ ξ (e z)
  have hsub : (Ω : Set ℂ) ⊆ complexClosedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hξi : ContDiffOn ℝ 1 ξ openStrip := (hξ.of_le (by simp)).mono
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hf : ContDiffOn ℝ 1 f (Ω : Set ℂ) := hξi.comp e.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hgraph : MapsTo (fun z : ℂ ↦ (e z, f z)) (Ω : Set ℂ)
      (closedStrip ×ˢ ball (0 : E) r) := by
    intro z hz
    refine ⟨Ioo_subset_Icc_self hz, ?_⟩
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm (e z)).trans_lt hsmall
  have harg : ContinuousOn (fun z : ℂ ↦ (e z, f z)) (Ω : Set ℂ) :=
    e.continuous.continuousOn.prodMk hf.continuousOn
  have hJ := hprincipal.continuousOn.comp harg hgraph
  have hη := (hlower.continuousOn.comp harg hgraph).neg
  have hc := (isWeakCauchyRiemannOn_iff_of_contDiffOn hf hJ hη).mp (hWeak.mono hsub)
  intro w hw
  let z := e.symm w
  have hz : z ∈ (Ω : Set ℂ) := by
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have hξd : DifferentiableAt ℝ ξ w :=
    (hξi.differentiableOn one_ne_zero w hw).differentiableAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
  have hξde : DifferentiableAt ℝ ξ (e z) := by simpa only [z, e.apply_symm_apply] using hξd
  have hd : fderiv ℝ f z = (fderiv ℝ ξ (e z)).comp e.toContinuousLinearMap := by
    exact (hξde.hasFDerivAt.comp z e.hasFDerivAt).fderiv
  have h := hc z hz
  rw [hd] at h
  change fderiv ℝ ξ (e z) (e 1) + principal (e z) (ξ (e z))
    (fderiv ℝ ξ (e z) (e Complex.I)) = -lower (e z) (ξ (e z)) at h
  have he : e z = w := e.apply_symm_apply w
  rw [he] at h
  simp only [e, Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at h
  exact add_eq_zero_iff_eq_neg.mpr h

end ClassicalEquation

section FinalEngine

variable [I.Boundaryless]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {D : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Arbitrary completed weak zeros have their actual smooth representative,
both literal brane edges, original raw jet/core, and true Hamiltonian PDE.
No represented-core, desired smoothness, native-strip existence, finite-energy
or zero/native-equivalence premise occurs.  The retained fibre cutoff does
not replace the original `S`, its operator, or its completed carrier. -/
theorem completedWeakZero_regular
    (C : AmbientGeometry (A := A) D)
    (S : SpatialStripTube I (M := M) δ planes)
    (hσ : form.IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → M))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → M))
    (hdim₀ : 2 * Module.finrank ℝ B₀ = Module.finrank ℝ E)
    (hdim₁ : 2 * Module.finrank ℝ B₁ = Module.finrank ℝ E)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.radius)
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × E ↦ principal q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × E ↦ lower q.1 q.2)
      (closedStrip ×ˢ ball (0 : E) r))
    (hcoeff : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) r,
      principal w x = S.pairPrincipalInFrame D w x ∧ lower w x = S.pairZerothResidualInFrame D w x)
    (hδ : 0 ≤ δ) (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsmall : ‖S.fullBoundedValue b‖ < r)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)))
    (hsupport₀ : ∀ s : ℝ, stripMap (S.map b) (s, 0) ∈ range j₀)
    (hsupport₁ : ∀ s : ℝ, stripMap (S.map b) (s, 1) ∈ range j₁)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (Q : PhysicalReadout C S b Z) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip ∧
      (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ (S.fullBoundedValue b : Point → E) ∧
      b ∈ S.core ∧ (∀ w ∈ openStrip, stripResidual D (S.map b) w = 0) := by
  have hinterior := weak_smooth_interior (S := S) (principal := principal) (lower := lower)
    (r := r) (hrS := hrS) (hcoeff := hcoeff) (b := b) (hb := hb)
    (hsmall := hsmall) (hWeak := hWeak) hprincipal hlower
  have hboundary₀ := weak_physical_smooth_at_boundary (C := C) (S := S)
    (principal := principal) (lower := lower) (r := r) (hr := hr) (hrS := hrS)
    (hcoeff := hcoeff) (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
    hσ j₀ hLag₀ hdim₀ false (by simpa [stripBoundaryTime] using hsupport₀)
  have hboundary₁ := weak_physical_smooth_at_boundary (C := C) (S := S)
    (principal := principal) (lower := lower) (r := r) (hr := hr) (hrS := hrS)
    (hcoeff := hcoeff) (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
    hσ j₁ hLag₁ hdim₁ true (by simpa [stripBoundaryTime] using hsupport₁)
  have hphysical : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) closedStrip := by
    intro w hw
    rcases w with ⟨s, t⟩
    change 0 ≤ t ∧ t ≤ 1 at hw
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · subst t
      exact hboundary₀ s
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · subst t
      exact hboundary₁ s
    have hi : (s, t) ∈ openStrip := ⟨h0, h1⟩
    exact ((hinterior.2 _ hi).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hi)).contMDiffWithinAt
  have hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip :=
    fun w hw ↦ coordinate_smooth_of_physical C S b Q hw (hphysical w hw)
  have hraw := S.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ
  have hcore := S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ
  refine ⟨hξ, hphysical, hraw, hcore, ?_⟩
  have hclass := weak_classicalEquation S principal lower r hprincipal hlower b hsmall hξ hWeak
  intro w hw
  apply (S.frame b w).injective
  rw [_root_.map_zero, S.frame_stripResidual_eq_pairCoefficients D hcore
    (S.fullBoundedValue b) hξ hraw hw]
  have hv : S.fullBoundedValue b w ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact ((S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hsmall
  rw [← (hcoeff w hw _ hv).1, ← (hcoeff w hw _ hv).2,
    fderivWithin_of_mem_nhds (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hw)]
  exact hclass w hw

end FinalEngine

section RelativeWeakOrigin

variable {Z P : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The weak input of the regularity engine comes from an arbitrary zero
of the original completed relative section.  Only the reference centre
equation and actual tail freezing are required, not the current-parameter
centre equation or any regularity of the unknown state. -/
theorem relativeZero_isWeakCauchyRiemannOn
    (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (reference : P)
    (G : P × (Z × E) → E →L[ℝ] E) (F : P × (Z × E) → E)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (L : ℝ) (hδ : 0 ≤ δ) (hbackground : background ∈ JainFirst.Analysis.boundedCompositionDomain U)
    (hcentre : ∀ w ∈ closedStrip, F (reference, background w, 0) = 0)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) (param : P)
    (hfreeze : ∀ w ∈ openStrip, L ≤ |w.1| →
      F (param, background w, S.fullBoundedValue b w) =
        F (reference, background w, S.fullBoundedValue b w))
    (hzero : S.spatialRelativeSection background U hU reference G F hG hF L (b, param) = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ G (param, background (z.re, z.im), x))
      (fun z x ↦ -F (param, background (z.re, z.im), x))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.fullBoundedValue b)
    (SpatialStripTube.coordinateWeakDerivative b)
    (fun w x ↦ G (param, background w, x)) (fun w x ↦ -F (param, background w, x))
    (S.fullBoundedValue b).continuous.continuousOn (S.fullBoundedValue_memLp hδ b)
    (SpatialStripTube.coordinateWeakDerivative_memLp hδ b) (S.fullBoundedValue_hasWeakFDeriv hδ b)
  filter_upwards [S.spatialRelativeSection_zero_weakEquation background U hU reference G F hG hF
    L hbackground hcentre b hb param hfreeze hzero] with w hw
  exact eq_neg_of_add_eq_zero_left hw

end RelativeWeakOrigin

end JainFirst.NativePairedCompletedZero

