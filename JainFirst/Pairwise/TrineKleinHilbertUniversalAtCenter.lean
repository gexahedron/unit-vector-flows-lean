module

public import JainFirst.Pairwise.TrineKleinHilbertPhysicalSection
public import JainFirst.Pairwise.TrineNativeCompanionFreeRegion
public import JainFirst.Pairwise.TrineSpatialReverseTrace
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompanionSurjectivity
import all JainFirst.Pairwise.TrineKleinHilbertAmbientAction
import all JainFirst.Pairwise.TrineHeightFrozenEndGraphs
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.StripDomain
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Surjectivity of the actual symmetric Hilbert derivative

The physical height-strip geometry supplies the open testing region,
localization and separation of the three other compactified companions.
The literal cutoff gives the common support window. These facts apply the
companion criterion to the original spatial state operator and the actual
parameter derivative of the same relative section.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Time" => ℝ × TrineProduct
local notation "Jets" => TrineSpatialJetFeatures
local notation "Λ" => HilbertParameters
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "AmbientEnd" => Ambient →L[ℝ] Ambient
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

private theorem continuous_trineKleinHilbertCompanion (i : Fin 4) :
    Continuous (fun q : Time ↦ trineKleinHilbertCompanion q i) := by
  fin_cases i
  · exact continuous_id
  · exact continuous_fst.prodMk (contMDiff_ambientAntipode.continuous.comp continuous_snd)
  · exact continuous_fst.prodMk (swapLast.continuous.comp continuous_snd)
  · exact continuous_fst.prodMk
      (swapLast.continuous.comp (contMDiff_ambientAntipode.continuous.comp continuous_snd))

private theorem continuous_trineKleinHilbertAmbientCompanion (i : Fin 4) :
    Continuous (fun q : Time ↦ trineKleinHilbertAmbientCompanion q i) :=
  (continuous_fst.comp (continuous_trineKleinHilbertCompanion i)).prodMk
    (contMDiff_trineSpatialInclusion.continuous.comp
      (continuous_snd.comp (continuous_trineKleinHilbertCompanion i)))

/-- The four actual continuous ambient time-target maps of one strip. -/
def trineKleinHilbertStripCompanion
    (f : C(ChordInterval × ChordInterval, TrineProduct)) (i : Fin 4) : C(ℂ, ℝ × Ambient) :=
  ⟨fun z ↦ trineKleinHilbertAmbientCompanion (z.im, stripMap f (z.re, z.im)) i,
    (continuous_trineKleinHilbertAmbientCompanion i).comp
      (Complex.continuous_im.prodMk (f.continuous.comp
        ((continuous_stripParameter.comp Complex.continuous_re).prodMk
          (continuous_projIcc.comp Complex.continuous_im))))⟩

/-- The actual state and parameter derivatives are jointly onto at every
escaping nonstationary height strip. The Fredholm hypothesis refers to
this same weighted state operator. All testing geometry, action continuity,
individual tail support and parameter reparametrization are constructed. -/
theorem trineKleinHilbert_universalDerivative_surjective
    (pair : Λ → StripData trineProductForm) (b₀ : Λ)
    {input output : HamiltonianChord (pair b₀) globalTrine globalEquators}
    (u : Strip (pair b₀) input output) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map (pair b₀))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map (pair b₀))
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (hFred : (S.spatialLinearization background U hU
      (trineSpatialResidualPrincipal u.map (pair b₀))
      (trineSpatialResidualZeroth u.map (pair b₀)) hG hF).IsFredholm)
    (B : Λ →L[ℝ] StripLp (E := Fibre) 4)
    (hParam : ∀ a : Λ, B a =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
      fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b₀ a)
    (hH : ∀ b, (pair b).hamiltonian = (pair b₀).hamiltonian)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ Bundle.TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hKI : Icc (0 : ℝ) 1 ×ˢ range trineSpatialInclusion ⊆ interior (K : Set (ℝ × Ambient)))
    (r : ℝ) (hr : 0 < r)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hHeight : ∀ t p, (pair b₀).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (rFrozen : ℝ) (hrFrozen : 0 < rFrozen)
    (hCut : ∀ q : Time, χ (q.1, trineSpatialInclusion q.2) ≠ 0 ↔
      q ∈ trineHeightFreeRegion rFrozen)
    (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      (pair b₀).complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            ((pair b₀).complexStructure.tangentEndomorphism (t, p) v))
    (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      (pair b₀).complexStructure.tangentEndomorphism (t, swapLast p)
        (mfderiv I₃ I₃ swapLast p v) =
          mfderiv I₃ I₃ swapLast p ((pair b₀).complexStructure.tangentEndomorphism (t, p) v))
    (hEscape : ∃ w ∈ Floer.openStrip, stripMap u.map w ∉ frozenEndRegion rFrozen) :
    Surjective ((S.spatialLinearization background U hU
      (trineSpatialResidualPrincipal u.map (pair b₀))
      (trineSpatialResidualZeroth u.map (pair b₀)) hG hF).coprod B) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let e := Complex.equivRealProdCLM
  let q (w : Point) : Time := (w.2, stripMap u.map w)
  let j (p : Time) : ℝ × Ambient := (p.1, trineSpatialInclusion p.2)
  have hi : Isometry trineSpatialInclusion := Isometry.of_dist_eq trineSpatialInclusion_dist
  have hj : IsInducing j := (isometry_id.prodMap hi).isUniformInducing.isInducing
  have hTubeMap : (fun w : Point ↦ S.tube (w, 0)) = stripMap u.map := by
    funext w
    calc
      S.tube (w, 0) = S.compactTube ((stripParameter w.1, chordParameter w.2), 0) :=
        (S.compactTube_pullback w 0).symm
      _ = S.map 0 (stripParameter w.1, chordParameter w.2) := (S.map_zero _).symm
      _ = stripMap u.map w := by rw [hmap]; rfl
  have hCutOff (p : Time) (hp : p ∉ trineHeightFreeRegion rFrozen) :
      χ (p.1, trineSpatialInclusion p.2) = 0 :=
    not_ne_iff.mp (fun h ↦ hp ((hCut p).mp h))
  have hOffTime (p : Time) (hp : p.1 ∉ Icc (0 : ℝ) 1) :
      χ (p.1, trineSpatialInclusion p.2) = 0 :=
    hCutOff p (fun h ↦ hp (Ioo_subset_Icc_self h.1))
  obtain ⟨L, hL, hActions⟩ := exists_trineKleinHilbert_currentSmoothAmbientActions_withTail
    u T S hTube hmap C₀ hSmooth₀ K χ hχ hOffTime
    (isOpen_trineHeightFrozenOpenRegion rFrozen)
    (disjoint_trineHeightFrozenOpenRegion_freeRegion rFrozen)
    (trineHeight_endGraphs_mem_frozenOpenRegion (pair b₀) ε hHeight hε hπ rFrozen hrFrozen u)
    (ambientAntipode_mem_trineHeightFreeRegion rFrozen)
    (swapLast_mem_trineHeightFreeRegion rFrozen) hCutOff
  obtain ⟨R, hR, hReq, hTail⟩ := hActions (θ b₀) (fun p ↦ (hCoeff b₀ p).1)
  obtain ⟨W, hW, hWne, hWsub, hFree⟩ := exists_trineHeight_regularCompanionFreeRegion
    ε (pair b₀) hHeight hρ hP u hu (isClosed_frozenEndRegion rFrozen) hEscape
  let Wc : Set ℂ := e ⁻¹' W
  have hWc : IsOpen Wc := hW.preimage e.continuous
  have hWcne : Wc.Nonempty := hWne.preimage e.surjective
  have hWΩ : Wc ⊆ openComplexStrip := fun z hz ↦ hWsub hz
  have hSquare (w : Point) (hw : w ∈ Floer.openStrip) :
      (trineSpatialResidualPrincipal u.map (pair b₀) (background w, 0)).comp
        (trineSpatialResidualPrincipal u.map (pair b₀) (background w, 0)) =
          -ContinuousLinearMap.id ℝ Fibre := by
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualPrincipal_square_neg u T S hTube w
      (Ioo_subset_Icc_self hw) 0 (mem_ball_self S.radius_pos)
  have hFree' (z : ℂ) (hz : z ∈ Wc) :
      trineKleinHilbertStripCompanion u.map 0 z ∈ interior (K : Set (ℝ × Ambient)) ∧
      |z.re| ≤ L ∧ Surjective (R 0 (z.re, z.im)) := by
    let w : Point := (z.re, z.im)
    have hw : w ∈ Floer.openStrip := hWsub hz
    have hχw : χ (w.2, trineSpatialInclusion (S.tube (w, 0))) ≠ 0 := by
      rw [congrFun hTubeMap w]
      exact (hCut (q w)).mpr ⟨hw, (hFree w hz).1⟩
    have hVel : mfderiv 𝓘(ℝ, Point) I₃ (fun v ↦ S.tube (v, 0)) w (0, 1) -
        chordVectorField (pair b₀) w.2 (S.tube (w, 0)) ≠ 0 := by
      rw [hTubeMap, congrFun hTubeMap w]
      exact (hFree w hz).2.1
    have hOnto : Surjective (R 0 w) := by
      rw [hReq 0 hw]
      exact surjective_trineKleinHilbertResidualAction_zero (pair b₀) χ S w _
        (hCoeff b₀ (w.2, S.tube (w, 0))).1 hχw hVel
    have hBound : |w.1| ≤ L := by
      by_contra! hFar
      have hZero := hTail 0 w hw hFar.le
      obtain ⟨v, hv⟩ := exists_ne (0 : Fibre)
      obtain ⟨a, ha⟩ := hOnto v
      rw [hZero] at ha
      exact hv ha.symm
    exact ⟨hKI ⟨Ioo_subset_Icc_self hw, mem_range_self _⟩, hBound, hOnto⟩
  have hInj (z : ℂ) (hz : z ∈ Wc) :
      (𝓝 (trineKleinHilbertStripCompanion u.map 0 z)).comap
        (trineKleinHilbertStripCompanion u.map 0) ≤ 𝓝 z := by
    change (𝓝 (j (q (e z)))).comap (j ∘ q ∘ e) ≤ 𝓝 z
    rw [← Filter.comap_comap, ← Filter.comap_comap, ← hj.nhds_eq_comap]
    exact (Filter.comap_mono (hFree (e z) hz).2.2.1).trans
      (e.toHomeomorph.isInducing.nhds_eq_comap z).symm.le
  have hSeparate (z : ℂ) (hz : z ∈ Wc) :
      ∃ N ∈ 𝓝 (trineKleinHilbertStripCompanion u.map 0 z),
        ∀ i : Fin 4, i ≠ 0 → ∀ v ∈ openComplexStrip,
          trineKleinHilbertStripCompanion u.map i v ∉ N := by
    obtain ⟨N, hN, hzN, hAvoid⟩ := exists_trineNative_companionWindow
      u.map (e z) (hWsub hz) (hFree (e z) hz).2.2.2
    have hNmem : N ∈ (𝓝 (j (q (e z)))).comap j := by
      rw [← hj.nhds_eq_comap]
      exact hN.mem_nhds hzN
    obtain ⟨N', hN', hNsub⟩ := Filter.mem_comap.mp hNmem
    refine ⟨N', hN', ?_⟩
    intro i hi0 v hv hvN
    have hNative : trineKleinHilbertCompanion (v.im, stripMap u.map (v.re, v.im)) i ∈ N :=
      hNsub hvN
    have ht : (chordParameter v.im : ℝ) = v.im :=
      congrArg Subtype.val (Set.projIcc_of_mem _ (Ioo_subset_Icc_self hv))
    fin_cases i
    · exact hi0 rfl
    · change (v.im, ambientAntipode (stripMap u.map (v.re, v.im))) ∈ N at hNative
      apply (hAvoid (stripParameter v.re) (chordParameter v.im)).1
      simpa only [stripMap, ht] using hNative
    · change (v.im, swapLast (stripMap u.map (v.re, v.im))) ∈ N at hNative
      apply (hAvoid (stripParameter v.re) (chordParameter v.im)).2.1
      simpa only [stripMap, ht] using hNative
    · change (v.im, swapLast (ambientAntipode (stripMap u.map (v.re, v.im)))) ∈ N at hNative
      apply (hAvoid (stripParameter v.re) (chordParameter v.im)).2.2
      simpa only [stripMap, ht, swapLast_ambientAntipode] using hNative
  have hB (a : Λ) : B a =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
      ∑ i : Fin 4, R i w (smoothAmbientHilbertMap K (fderiv ℝ θ b₀ a)
        (trineKleinHilbertStripCompanion u.map i (Complex.equivRealProdCLM.symm w))) := by
    filter_upwards [hParam a,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hwS
    rw [hw, fderiv_trineKleinHilbert_pairZerothResidual_ambient_sum
      (pair b₀) C₀ K χ r pair hH hCoeff S w b₀ a]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hReq i hwS]
    congr 1
    simp only [trineKleinHilbertStripCompanion, ContinuousMap.coe_mk,
      Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, Complex.I_im, mul_one, zero_add]
    rw [congrFun hTubeMap w]
  exact S.spatialLinearization_companionHilbert_surjective background U hU
    (trineSpatialResidualPrincipal u.map (pair b₀)) (trineSpatialResidualZeroth u.map (pair b₀))
    hG hF hbackground
    ((contDiffOn_trineSpatialJetBackground u T background hJet).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    hSquare hFred B hL K 0 (trineKleinHilbertStripCompanion u.map) R
    (fun i ↦ (hR i).continuousOn) hTail (fderiv ℝ θ b₀) (surjective_fderiv_univBall hr b₀)
    hB hWc hWcne hWΩ hFree' hInj hSeparate

end JainFirst.Pairwise.TrineAmbient
