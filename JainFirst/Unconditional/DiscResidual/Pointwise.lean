module

public import JainFirst.Unconditional.DiscResidual.Flow
public import JainFirst.Unconditional.DiscResidual.Profile
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The pointwise residual of the actual disc preglue

Action `face-pregluing--disc-residual`, Agent B (geometry).

Setting of `NativeDiscFacePreglueCompactification.lean`: `A : StripData form` on a compact
boundaryless manifold, `hω : form.IsNondegenerate`, a chord `x`, a side `upper`, an attached
disc `d`, and the holomorphicity of `d.disc` for the datum's structure frozen at the side time.

* `stripResidual_compactifiedMap_eq`: at every point of the open strip the original residual of
  `compactifiedMap hω d node hε` is `dφ_t(∂_s v) + J_t(dφ_t(∂_t v))`, `φ_t = chordFlow A t₀ t`,
  `v = markedDiscMap d node ε` (the flow equation removes the Hamiltonian term).
* `hasMFDerivAt_markedDiscMap`: `dv = dD^{closed disc}(mark · dw)` at every point of the open
  strip, including points whose disc coordinate lies on the unit circle.
* (D2) `stripResidual_compactifiedMap_eq_zero`: the residual vanishes wherever
  `1/4 ≤ ‖ζ‖`, in particular wherever `1/4 ≤ |z.1 - node|`.
* (D3) `exists_residualNorm_le_profile`: one constant `C`, chosen before the node and the scale,
  with `residualNorm ≤ C · profile ε ζ` on the whole open strip for every `0 < ε ≤ 1`.
-/

@[expose] public noncomputable section

open Bundle Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

theorem isOpen_openStrip : IsOpen Floer.openStrip :=
  isOpen_Ioo.preimage continuous_snd

theorem openStrip_mem_nhds {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) : Floer.openStrip ∈ 𝓝 z :=
  isOpen_openStrip.mem_nhds hz

theorem closedStrip_mem_nhds {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) : Floer.closedStrip ∈ 𝓝 z :=
  Filter.mem_of_superset (openStrip_mem_nhds hz) openStrip_subset_closedStrip

/-- The point of the closed disc read by the insertion. -/
def insertionPoint (d : AttachedDisc x upper) (node ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (d.mark : ℂ) * discCoordinate upper node ε p

theorem norm_mark (d : AttachedDisc x upper) : ‖(d.mark : ℂ)‖ = 1 := by
  simpa only [discBoundary, mem_sphere_zero_iff_norm] using d.mark.property

theorem insertionPoint_mem_closedDisc (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    insertionPoint d node ε p ∈ closedDisc := by
  rw [closedDisc, mem_closedBall_zero_iff, insertionPoint, norm_mul, norm_mark, one_mul]
  exact discCoordinate_norm_le_one upper node hε hp

theorem insertionPoint_mem_openDisc (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ Floer.openStrip)
    (hnear : ‖sideCoordinate upper node p‖ < 1 / 4) :
    insertionPoint d node ε p ∈ openDisc := by
  rw [openDisc, mem_ball_zero_iff, insertionPoint, norm_mul, norm_mark, one_mul]
  exact norm_discCoordinate_lt_one upper node hε hp hnear

/-- The derivative of the insertion point. -/
def insertionDeriv (d : AttachedDisc x upper) (node ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (d.mark : ℂ) • fderiv ℝ (discCoordinate upper node ε) p

theorem hasFDerivAt_insertionPoint (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    HasFDerivAt (insertionPoint d node ε) (insertionDeriv d node ε p) p :=
  (differentiableAt_discCoordinate upper node hε hp).hasFDerivAt.const_smul (d.mark : ℂ)

theorem insertionDeriv_apply (d : AttachedDisc x upper) (node ε : ℝ) (p h : ℝ × ℝ) :
    insertionDeriv d node ε p h = (d.mark : ℂ) * fderiv ℝ (discCoordinate upper node ε) p h :=
  rfl

theorem norm_insertionDeriv_apply (d : AttachedDisc x upper) (node ε : ℝ) (p h : ℝ × ℝ) :
    ‖insertionDeriv d node ε p h‖ = ‖fderiv ℝ (discCoordinate upper node ε) p h‖ := by
  rw [insertionDeriv_apply, norm_mul, norm_mark, one_mul]

/-- The derivative of the inserted disc map at every point of the open strip, read through the
derivative of the disc within the closed disc. -/
theorem hasMFDerivAt_markedDiscMap (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z
      ((mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)).comp
        (insertionDeriv d node ε z)) := by
  have hzc := openStrip_subset_closedStrip hz
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
      (mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)) :=
    ((d.disc.smooth _ (insertionPoint_mem_closedDisc d node hε hzc)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
  have hg : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (insertionPoint d node ε) Floer.openStrip z
      (insertionDeriv d node ε z) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_insertionPoint d node hε hzc)).hasMFDerivWithinAt
  have h := HasMFDerivWithinAt.comp z hD hg
    (fun p hp ↦ insertionPoint_mem_closedDisc d node hε (openStrip_subset_closedStrip hp))
  exact h.hasMFDerivAt (openStrip_mem_nhds hz)

theorem mfderiv_markedDiscMap (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (h : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z h =
      mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
        (insertionDeriv d node ε z h) := by
  rw [(hasMFDerivAt_markedDiscMap d node hε hz).mfderiv]
  rfl

/-- The time derivative of the actual flow. -/
theorem mfderiv_chordFlow_time (hω : form.IsNondegenerate) (t₀ t : ℝ) (y : M) (s : ℝ) :
    mfderiv 𝓘(ℝ) I (fun u ↦ chordFlow A t₀ u y) t s =
      s • chordVectorField A t (chordFlow A t₀ t y) := by
  rw [(chordFlow_hasMFDerivAt A hω t₀ t y).mfderiv]
  rfl

/-- The derivative of the physical trial map: the time derivative contributes exactly the
Hamiltonian vector field. -/
theorem mfderiv_physicalMap (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (h : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (physicalMap d node ε) z h =
      h.2 • chordVectorField A z.2 (chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z)) +
        mfderiv I I (chordFlow A (sideTime upper) z.2) (markedDiscMap d node ε z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z h) := by
  set Φ : ℝ × M → M := Function.uncurry (fun t y ↦ chordFlow A (sideTime upper) t y)
  have hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ := contMDiff_uncurry_chordFlow A hω (sideTime upper)
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z :=
    (hasMFDerivAt_markedDiscMap d node hε hz).mdifferentiableAt
  have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.snd : ℝ × ℝ → ℝ) z :=
    differentiableAt_snd.mdifferentiableAt
  have hpair : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ (p.2, markedDiscMap d node ε p)) z := hsnd.prodMk hv
  have hΦd : MDifferentiableAt (𝓘(ℝ).prod I) I Φ (z.2, markedDiscMap d node ε z) :=
    (hΦ.mdifferentiable (by simp)) _
  have hcomp : physicalMap d node ε = Φ ∘ (fun p : ℝ × ℝ ↦ (p.2, markedDiscMap d node ε p)) :=
    rfl
  rw [hcomp, mfderiv_comp z hΦd hpair]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hs : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.snd : ℝ × ℝ → ℝ) z h = h.2 := by
    rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl
  rw [mfderiv_prodMk hsnd hv, mfderiv_prod_eq_add_apply hΦd]
  change mfderiv 𝓘(ℝ) I (fun s ↦ Φ (s, markedDiscMap d node ε z)) z.2
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd z h) +
      mfderiv I I (fun y ↦ Φ (z.2, y)) (markedDiscMap d node ε z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z h) = _
  rw [hs]
  congr 1
  exact mfderiv_chordFlow_time hω (sideTime upper) z.2 (markedDiscMap d node ε z) h.2

/-- The residual of the actual compactified preglue at a point of the open strip. -/
theorem stripResidual_compactifiedMap_eq (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    stripResidual A (compactifiedMap hω d node hε) z =
      mfderiv I I (chordFlow A (sideTime upper) z.2) (markedDiscMap d node ε z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z (1, 0)) +
        A.complexStructure.tangentEndomorphism
          (z.2, chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z))
          (mfderiv I I (chordFlow A (sideTime upper) z.2) (markedDiscMap d node ε z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z (0, 1))) := by
  have hEv : stripMap (compactifiedMap hω d node hε) =ᶠ[𝓝 z] physicalMap d node ε :=
    Filter.mem_of_superset (closedStrip_mem_nhds hz)
      (fun p hp ↦ compactifiedMap_stripMap hω d node hε hp)
  have hpt : stripMap (compactifiedMap hω d node hε) z = physicalMap d node ε z :=
    hEv.eq_of_nhds
  have hmf : ∀ v : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (compactifiedMap hω d node hε)) z v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (physicalMap d node ε) z v := fun v ↦ by
    rw [hEv.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)]
    rfl
  unfold stripResidual stripTimeDerivative
  rw [hmf, hmf, mfderiv_physicalMap hω d node hε hz, mfderiv_physicalMap hω d node hε hz]
  simp only [zero_smul, zero_add, one_smul]
  rw [hpt]
  congr 2
  change chordVectorField A z.2 (chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z)) +
      mfderiv I I (chordFlow A (sideTime upper) z.2) (markedDiscMap d node ε z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (markedDiscMap d node ε) z (0, 1)) -
      chordVectorField A z.2 (chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z)) = _
  abel


/-- The residual read through the derivative of the insertion point and the derivative of the
disc within the closed disc. -/
theorem stripResidual_compactifiedMap_eq_insertion (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Floer.openStrip) :
    stripResidual A (compactifiedMap hω d node hε) z =
      flowTransport A (sideTime upper) z.2 ⟨markedDiscMap d node ε z,
          mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
            (insertionDeriv d node ε z (1, 0))⟩ +
        A.complexStructure.tangentEndomorphism
          (z.2, chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z))
          (flowTransport A (sideTime upper) z.2 ⟨markedDiscMap d node ε z,
            mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc (insertionPoint d node ε z)
              (insertionDeriv d node ε z (0, 1))⟩) := by
  rw [stripResidual_compactifiedMap_eq hω d node hε hz, mfderiv_markedDiscMap d node hε hz,
    mfderiv_markedDiscMap d node hε hz]
  rfl

/-- The base point of the residual is the physical trial map. -/
theorem stripMap_compactifiedMap_eq (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    stripMap (compactifiedMap hω d node hε) z =
      chordFlow A (sideTime upper) z.2 (markedDiscMap d node ε z) :=
  compactifiedMap_stripMap hω d node hε (openStrip_subset_closedStrip hz)

theorem tameNorm_congr_base (t : ℝ) {y y' : M} (h : y = y') (v : TangentSpace I y) :
    tameNorm A t y v = tameNorm A t y' v := by
  subst h
  rfl

/-! ### (D2) The residual vanishes off the insertion region -/

/-- (D2) The residual of the actual compactified preglue vanishes at every point of the open
strip with `1/4 ≤ ‖ζ‖`. -/
theorem stripResidual_compactifiedMap_eq_zero (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Floer.openStrip) (hfar : 1 / 4 ≤ ‖sideCoordinate upper node z‖) :
    stripResidual A (compactifiedMap hω d node hε) z = 0 := by
  have h0 : ∀ h : ℝ × ℝ, insertionDeriv d node ε z h = 0 := fun h ↦ by
    simp [insertionDeriv_apply, fderiv_discCoordinate_of_one_quarter_le upper node ε hfar]
  rw [stripResidual_compactifiedMap_eq_insertion hω d node hε hz, h0, h0]
  simp only [flowTransport, map_zero, add_zero]

/-- (D2) In particular the residual vanishes wherever `1/4 ≤ |z.1 - node|`. -/
theorem stripResidual_compactifiedMap_eq_zero_of_far (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z ∈ Floer.openStrip) (hfar : 1 / 4 ≤ |z.1 - node|) :
    stripResidual A (compactifiedMap hω d node hε) z = 0 :=
  stripResidual_compactifiedMap_eq_zero hω d node hε hz
    (hfar.trans (abs_longitudinal_le_norm_sideCoordinate upper node z))

/-! ### Holomorphicity for the structure frozen at the side time -/

theorem freezeSmooth_apply_eq (t₀ : ℝ) (y : M) (v : TangentSpace I y) :
    (A.complexStructure.freezeSmooth t₀) y v = A.complexStructure.tangentEndomorphism (t₀, y) v := by
  change (A.complexStructure.freezeSmooth t₀).toEndomorphism y v = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact A.complexStructure.freeze_apply t₀ y v

/-- A disc holomorphic for the frozen structure turns `i` into `J_{t₀}` in every direction, at
interior points, read within the closed disc. -/
theorem mfderivWithin_I_mul {L : Set M} {D : Disc I L} {t₀ : ℝ}
    (hd : D.IsHolomorphic (A.complexStructure.freezeSmooth t₀)) {w : ℂ} (hw : w ∈ openDisc)
    (a : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w (Complex.I * a) =
      A.complexStructure.tangentEndomorphism (t₀, D w)
        (mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w a) := by
  have hnhds : closedDisc ∈ 𝓝 w :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
  rw [mfderivWithin_of_mem_nhds hnhds]
  have hI : mfderiv 𝓘(ℝ, ℂ) I D w Complex.I =
      A.complexStructure.tangentEndomorphism (t₀, D w) (mfderiv 𝓘(ℝ, ℂ) I D w (1 : ℂ)) := by
    rw [← freezeSmooth_apply_eq]
    exact hd w hw
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIa : Complex.I * a = a.re • Complex.I + (-a.im) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [hIa]
  conv_rhs => rw [ha]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hI,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, smul_neg, neg_smul]

/-! ### (D3) The pointwise bound -/

/-- (D3) One constant `C`, depending only on the datum, the chord, the side and the attached
disc, chosen before the node and the scale: the residual of the actual compactified preglue is
bounded by `C · profile ε ζ` at every point of the open strip, for every node and every
`0 < ε ≤ 1`. -/
theorem exists_residualNorm_le_profile (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (compactifiedMap hω d node hε) z ≤
        C * profile ε (sideCoordinate upper node z) := by
  set t₀ := sideTime upper with ht₀def
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by
    rw [ht₀def, sideTime]
    split_ifs <;> simp
  obtain ⟨K₁, hK₁, hdef⟩ := exists_disc_flowDefect_bound A hω ht₀ d.disc.smooth
  obtain ⟨K₂, hK₂, htr⟩ := exists_disc_flowTransport_bound A hω t₀ d.disc.smooth
  obtain ⟨c, hc, htrans⟩ := exists_fderiv_discCoordinate_transition_bound
  refine ⟨2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂, by positivity, ?_⟩
  intro node ε hε hε1 z hz
  have hzc : z ∈ Floer.closedStrip := openStrip_subset_closedStrip hz
  have ht : z.2 ∈ Icc (0 : ℝ) 1 := hzc
  set ζ := sideCoordinate upper node z with hζ
  have hprof0 : 0 ≤ profile ε ζ := profile_sideCoordinate_nonneg upper node hε.le hzc
  set q := insertionPoint d node ε z with hq
  set y := markedDiscMap d node ε z with hy
  have hyq : y = d.disc q := rfl
  have hq₁ : q ∈ closedDisc := insertionPoint_mem_closedDisc d node hε hzc
  set Λ := mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc q with hΛ
  set a := insertionDeriv d node ε z (1, 0) with ha
  set b := insertionDeriv d node ε z (0, 1) with hb
  have hbase : residualNorm A (compactifiedMap hω d node hε) z =
      tameNorm A z.2 (chordFlow A t₀ z.2 y)
        (flowTransport A t₀ z.2 ⟨y, Λ a⟩ +
          A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
            (flowTransport A t₀ z.2 ⟨y, Λ b⟩)) := by
    unfold residualNorm
    rw [tameNorm_congr_base (A := A) z.2 (stripMap_compactifiedMap_eq hω d node hε hz),
      stripResidual_compactifiedMap_eq_insertion hω d node hε hz]
  rcases lt_or_ge ‖ζ‖ (1 / 4) with hnear | hfar
  · rcases lt_or_ge ‖ζ‖ (1 / 8) with hcore | htr8
    · -- the core: the frozen Cauchy–Riemann defect
      have hq₀ : q ∈ openDisc := insertionPoint_mem_openDisc d node hε hz hnear
      have hba : b = Complex.I * a := by
        rw [hb, ha, insertionDeriv_apply, insertionDeriv_apply,
          fderiv_discCoordinate_core_cauchyRiemann upper node hε hzc hcore]
        ring
      have hR : flowTransport A t₀ z.2 ⟨y, Λ a⟩ +
          A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
            (flowTransport A t₀ z.2 ⟨y, Λ b⟩) = flowDefect A t₀ z.2 ⟨y, Λ a⟩ := by
        rw [hba, hΛ, mfderivWithin_I_mul hd hq₀ a]
        rfl
      rw [hbase, hR]
      have hsq := hdef q hq₁ a z.2 ht
      have hna : ‖a‖ ≤ 2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) := by
        rw [ha, norm_insertionDeriv_apply]
        exact norm_fderiv_discCoordinate_core_le upper node hε hzc hcore
      have hti : |z.2 - t₀| = ζ.im := abs_sub_sideTime_eq_im upper node hzc
      have him0 : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hzc
      have hden : 0 < ζ.re ^ 2 + (ζ.im + ε) ^ 2 := by positivity
      have hbound : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowDefect A t₀ z.2 ⟨y, Λ a⟩) ≤
          Real.sqrt K₁ * ‖a‖ * |z.2 - t₀| := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        have h1 : flowDefectSq A t₀ ⟨y, Λ a⟩ z.2 =
            tameNormSq A z.2 (chordFlow A t₀ z.2 y) (flowDefect A t₀ z.2 ⟨y, Λ a⟩) := rfl
        rw [← h1, mul_pow, mul_pow, Real.sq_sqrt hK₁, sq_abs]
        exact hsq
      have hcoreprof := core_le_profile_of_lt hε.le hnear
      calc _ ≤ Real.sqrt K₁ * ‖a‖ * |z.2 - t₀| := hbound
        _ ≤ Real.sqrt K₁ * (2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2)) * ζ.im := by
            rw [hti]
            gcongr
        _ = 2 * Real.sqrt K₁ * (ε * ζ.im / (ζ.re ^ 2 + (ζ.im + ε) ^ 2)) := by
            field_simp
        _ ≤ 2 * Real.sqrt K₁ * profile ε ζ := by gcongr
        _ ≤ (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * profile ε ζ := by
            gcongr
            have : 0 ≤ 2 * c * Real.sqrt K₂ := by positivity
            linarith
    · -- the transition region
      obtain ⟨-, hc10, hc01⟩ := htrans upper node ε hε hε1 z hzc htr8
      have hna : ‖a‖ ≤ c * ε := by rw [ha, norm_insertionDeriv_apply]; exact hc10
      have hnb : ‖b‖ ≤ c * ε := by rw [hb, norm_insertionDeriv_apply]; exact hc01
      have hTa : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) ≤
          Real.sqrt K₂ * ‖a‖ := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hK₂]
        exact htr q hq₁ a z.2 ht
      have hTb : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ b⟩) ≤
          Real.sqrt K₂ * ‖b‖ := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hK₂]
        exact htr q hq₁ b z.2 ht
      have hεprof := le_profile_of_lt hε.le (sideCoordinate_im_nonneg upper node hzc) hnear
      rw [hbase]
      calc _ ≤ tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) +
            tameNorm A z.2 (chordFlow A t₀ z.2 y)
              (A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
                (flowTransport A t₀ z.2 ⟨y, Λ b⟩)) := tameNorm_add_le A z.2 _ _ _
        _ = tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) +
            tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ b⟩) := by
            rw [tameNorm_J]
        _ ≤ Real.sqrt K₂ * (c * ε) + Real.sqrt K₂ * (c * ε) := by
            gcongr
            · exact hTa.trans (by gcongr)
            · exact hTb.trans (by gcongr)
        _ = 2 * c * Real.sqrt K₂ * ε := by ring
        _ ≤ 2 * c * Real.sqrt K₂ * profile ε ζ := by gcongr
        _ ≤ (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * profile ε ζ := by
            gcongr
            have : 0 ≤ 2 * Real.sqrt K₁ := by positivity
            linarith
  · -- the far region: the residual vanishes
    have h0 := stripResidual_compactifiedMap_eq_zero hω d node hε hz hfar
    unfold residualNorm
    rw [h0, tameNorm_zero]
    positivity

end JainFirst.Unconditional.DiscResidual
