module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.DiscAnalysis
public import JainFirst.CompactnessG3a
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.StableExtraction2Area
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import JainFirst.StableExtractionReparametrize
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Native strip bubble types and a uniform energy cost

An interior bubble is a nonconstant sphere for the structure frozen at some
strip time. A boundary bubble is a nonconstant disc for the prescribed fixed
structure, together with its boundary label. These are actual holomorphic maps,
not certificates asserting that extraction has occurred.

The smooth native time family has continuous spatial jets. Compactness of the
time interval and the existing compact-family gap therefore give one positive
cost for all interior bubbles. The two fixed-structure disc gaps give one cost
for both boundary labels. No strip regularity or index assumption is used.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {form : SmoothTwoForm I M}

/-- A native time-dependent strip structure is jointly smooth in time and target
coordinates on each preferred target chart. -/
theorem contDiffOn_native_structure_inChart [I.Boundaryless]
    (D : Floer.StripData form) (x : M) :
    ContDiffOn ℝ ∞ (D.complexStructure.inChart (0, x))
      (univ ×ˢ (extChartAt I x).target) := by
  simpa only [extChartAt_prod_target, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target] using D.complexStructure.contDiffOn_inChart (0, x)

/-- Freezing the native time-family chart agrees with the chart of the actual
frozen smooth structure. This includes the boundary times. -/
theorem native_structure_inChart_eq_frozen (D : Floer.StripData form)
    (x : M) (t : ℝ) :
    (fun y ↦ D.complexStructure.inChart (0, x) (t, y)) =
      (D.complexStructure.freezeSmooth t).inChart x := by
  funext y
  rw [ContMDiffAlmostComplexStructureFamily.inChart_mk]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq]
  rw [← SmoothAlmostComplexStructure.toContMDiff_inChart (n := ⊤)]
  congr 2
  ext p v
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]

/-- The jointly smooth native family has continuous spatial jets of every order
in each preferred target chart, jointly with the strip time. -/
theorem continuousOn_frozen_structure_jets [I.Boundaryless]
    (D : Floer.StripData form) (x : M) (k : ℕ) :
    ContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ k
      ((D.complexStructure.freezeSmooth q.1).inChart x) q.2)
      (univ ×ˢ (extChartAt I x).target) := by
  have hO := isOpen_extChartAt_target (I := I) x
  have hc := ContDiffOn.continuousOn_iteratedFDerivWithin_prod_right
    (contDiffOn_native_structure_inChart D x)
    (isOpen_univ.prod hO).uniqueDiffOn k (by simp)
  apply hc.congr
  intro q hq
  change iteratedFDeriv ℝ k ((D.complexStructure.freezeSmooth q.1).inChart x) q.2 =
    iteratedFDerivWithin ℝ k (fun y ↦ D.complexStructure.inChart (0, x) (q.1, y))
      (extChartAt I x).target q.2
  rw [iteratedFDerivWithin_of_isOpen k hO hq.2, native_structure_inChart_eq_frozen]

/-- Nonconstant strip bubbles, retaining the frozen interior time or the boundary
label. Boundary discs always use the supplied fixed structure `J₀`. -/
def BubbleComponent (D : Floer.StripData form) (J₀ : SmoothAlmostComplexStructure I M)
    (L : Fin 2 → Set M) :=
  (Σ t : Floer.ChordInterval,
    {u : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth (t : ℝ)) //
      ∃ x y, u.val x ≠ u.val y}) ⊕
    (Σ b : Fin 2, {u : Floer.HolomorphicDisc I (L b) J₀ // u.val.Nonconstant})

/-- Symplectic energy of an actual sphere or boundary disc component. -/
def BubbleComponent.energy {D : Floer.StripData form}
    {J₀ : SmoothAlmostComplexStructure I M} {L : Fin 2 → Set M}
    (b : BubbleComponent D J₀ L) : ℝ :=
  match b with
  | .inl ⟨_, u⟩ => u.val.area form
  | .inr ⟨_, u⟩ => u.val.val.area form

/-- Every native holomorphic sphere has integrable affine area density. Smoothness
at infinity supplies the missing estimate on the unbounded affine chart. -/
theorem integrable_sphere_areaDensity [I.Boundaryless]
    {J : SmoothAlmostComplexStructure I M} (u : Floer.HolomorphicSphere J) :
    Integrable (boundaryAreaDensity form (fun z : ℂ ↦ u.val (z : OnePoint ℂ)) univ) := by
  let v : ℂ → M := fun z ↦ u.val (z : OnePoint ℂ)
  let w := Function.update (fun z : ℂ ↦ u.val (z⁻¹ : ℂ)) 0 (u.val OnePoint.infty)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hi : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3
      (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hv : ContMDiff 𝓘(ℝ, ℂ) I 3 v := (u.property.1.of_le (by simp)).comp hc
  have hw : ContMDiffOn 𝓘(ℝ, ℂ) I 3 w (closedBall 0 1) := by
    apply ((u.property.1.of_le (by simp)).comp hi).contMDiffOn.congr
    intro z _
    by_cases hz : z = 0
    · simp [w, hz]
    · simp [w, Function.comp_apply, Function.update_of_ne hz,
        OnePoint.invChart_symm_of_ne_zero hz]
  let D := closedBall (0 : ℂ) 1
  let T := ball (0 : ℂ) 1 \ {0}
  let g (z : ℂ) := z⁻¹
  have hT : IsOpen T := isOpen_ball.sdiff isClosed_singleton
  have hTD : T ⊆ D := sdiff_subset.trans ball_subset_closedBall
  have hg (z : ℂ) (hz : z ∈ T) : DifferentiableAt ℂ g z := differentiableAt_inv hz.2
  have hginj : InjOn g T := fun _ _ _ _ hz ↦ inv_injective hz
  have himage : g '' T = Dᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 (show z ≠ 0 from hz.2)
      intro h
      have h₁ := mem_closedBall_zero_iff.mp h
      rw [show g z = z⁻¹ from rfl, norm_inv, inv_le_one₀ hn] at h₁
      exact (not_le_of_gt (mem_ball_zero_iff.mp hz.1)) h₁
    · intro z hz
      have hz₁ : 1 < ‖z‖ := not_le.mp fun h ↦ hz (mem_closedBall_zero_iff.2 h)
      have hz₀ : z ≠ 0 := by rintro rfl; norm_num at hz₁
      refine ⟨z⁻¹, ⟨mem_ball_zero_iff.2 ?_, inv_ne_zero hz₀⟩, inv_inv _⟩
      simpa only [norm_inv] using inv_lt_one_of_one_lt₀ hz₁
  let a := boundaryAreaDensity form v univ
  let b := boundaryAreaDensity form w D
  have ha : IntegrableOn a D :=
    ((StableExtraction.continuousOn_boundaryAreaDensity form uniqueDiffOn_univ
      (hv.of_le (by norm_num)).contMDiffOn).mono (subset_univ D)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hD : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  have hb : IntegrableOn b T :=
    (StableExtraction.continuousOn_boundaryAreaDensity form hD
      (hw.of_le (by norm_num))).integrableOn_compact
      (isCompact_closedBall _ _) |>.mono_set hTD
  have hwg : EqOn w (v ∘ g) T := fun z hz ↦ Function.update_of_ne (show z ≠ 0 from hz.2) _ _
  have heq (z : ℂ) (hz : z ∈ T) : b z = ‖deriv g z‖ ^ 2 • a (g z) := by
    have hm (q : ℂ) : mfderivWithin 𝓘(ℝ, ℂ) I w D z q =
        mfderivWithin 𝓘(ℝ, ℂ) I (v ∘ g) T z q := by
      have hWD : mfderivWithin 𝓘(ℝ, ℂ) I w D z = mfderiv 𝓘(ℝ, ℂ) I w z :=
        mfderivWithin_of_mem_nhds (mem_of_superset (hT.mem_nhds hz) hTD)
      have hWT : mfderivWithin 𝓘(ℝ, ℂ) I w T z = mfderiv 𝓘(ℝ, ℂ) I w z :=
        mfderivWithin_of_mem_nhds (hT.mem_nhds hz)
      rw [hWD, ← hWT, mfderivWithin_congr_of_mem hwg hz]
      rfl
    have he := StableExtraction.boundaryAreaDensity_comp_complex form
      (hT.uniqueDiffOn z hz) (mapsTo_univ _ _) (hg z hz)
      ((hv.mdifferentiable (by norm_num) (g z)).mdifferentiableWithinAt)
    exact (show b z = boundaryAreaDensity form (v ∘ g) T z from by
      simp only [b, boundaryAreaDensity, hm]
      let D' := mfderivWithin 𝓘(ℝ, ℂ) I (v ∘ g) T z
      exact congrArg (fun m : M ↦ form.eval₂ m (D' (1 : ℂ)) (D' Complex.I)) (hwg hz)).trans he
  have ha' : IntegrableOn a Dᶜ := by
    rw [← himage,
      integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hg hT.measurableSet hginj]
    exact (integrableOn_congr_fun heq hT.measurableSet).1 hb
  simpa only [union_compl_self, integrableOn_univ] using ha.union ha'

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]

/-- All nonconstant spheres for structures frozen at native strip times in `[0,1]`
have one positive energy gap. The sphere equation is needed only in its affine
coordinate, exactly as in `Floer.HolomorphicSphere`. -/
theorem exists_pos_frozen_sphere_energy_gap (D : Floer.StripData form) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth t),
        (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area form := by
  let gap (δ t : ℝ) : Prop :=
    ∀ u : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth t),
      (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area form
  change ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, gap δ t
  by_contra hn
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hbad (n : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1, ¬ gap (a n) t := by
    by_contra h
    apply hn
    refine ⟨a n, by dsimp [a]; positivity, fun t ht ↦ ?_⟩
    by_contra hg
    exact h ⟨t, ht, hg⟩
  choose t ht hbad using hbad
  obtain ⟨t₀, ht₀, σ, hσ, htend⟩ := isCompact_Icc.isSeqCompact ht
  let p (q : OnePoint ℕ) : ℝ := q.elim t₀ (t ∘ σ)
  have hp : Continuous p := (OnePoint.continuous_iff_from_nat p).2 (by
    simpa [p, Function.comp_def] using htend)
  have hJ (q : OnePoint ℕ) : form.Tames (D.complexStructure.freezeSmooth (p q)) := by
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth (p q)).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism] using
      D.tame (p q) x v hv
  have hconv (x : M) (z : E) (hz : z ∈ (extChartAt I x).target) :
      TendstoContDiffAt ℝ 3 (fun q ↦ (D.complexStructure.freezeSmooth (p q)).inChart x)
        ((D.complexStructure.freezeSmooth (p OnePoint.infty)).inChart x)
        (𝓝 OnePoint.infty) z := by
    rw [tendstoContDiffAt_iff]
    intro k _
    have hcont := (continuousOn_frozen_structure_jets D x k).comp
      (hp.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      (show MapsTo (fun q : OnePoint ℕ × E ↦ (p q.1, q.2))
        (univ ×ˢ (extChartAt I x).target) (univ ×ˢ (extChartAt I x).target) from
        fun q hq ↦ ⟨mem_univ _, hq.2⟩)
    have hnear : univ ×ˢ (extChartAt I x).target ∈ 𝓝 ((OnePoint.infty : OnePoint ℕ), z) :=
      (isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ _, hz⟩
    have h := (hcont.continuousAt hnear).tendsto
    rw [nhds_prod_eq] at h
    exact h
  obtain ⟨δ, hδ, hgap⟩ := exists_eventually_pos_plane_area_gap hJ hconv
  have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat id).1 continuous_id
  have ha : ∀ᶠ n in atTop, a (σ n) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop) (Iio_mem_nhds hδ)
  obtain ⟨n, hnδ, hg⟩ := (ha.and (hnat.eventually hgap)).exists
  apply hbad (σ n)
  intro u hnc
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hnonconst : ¬ ∃ x, EqOn (fun z : ℂ ↦ u.val (z : OnePoint ℂ))
      (fun _ ↦ x) univ := by
    rintro ⟨x, hx⟩
    have heq : ∀ z, u.val z = x := fun z ↦ OnePoint.denseRange_coe.induction_on z
      (isClosed_singleton.preimage u.property.1.continuous) (fun w ↦ hx (mem_univ w))
    obtain ⟨y, z, hyz⟩ := hnc
    exact hyz ((heq y).trans (heq z).symm)
  exact hnδ.le.trans (hg ((u.property.1.of_le (by simp)).comp hc)
    u.property.2 (integrable_sphere_areaDensity u) hnonconst)

variable
  {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  {N : Fin 2 → Type} [∀ b, TopologicalSpace (N b)] [∀ b, CompactSpace (N b)]
  [∀ b, ChartedSpace H' (N b)] [∀ b, IsManifold I' ∞ (N b)]
  {j : (b : Fin 2) → N b → M} {hω : form.IsNondegenerate}

/-- One positive energy cost applies to every frozen-time sphere and every
fixed-structure disc on either of the two compact Lagrangian boundary labels.
The continuity of the native family's spatial jets is proved internally. -/
theorem exists_pos_bubble_energy_gap (D : Floer.StripData form)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hL : ∀ b, hω.IsLagrangianEmbedding I' (j b)) :
    ∃ δ > 0, ∀ b : BubbleComponent D J₀ (fun b ↦ range (j b)), δ ≤ b.energy := by
  obtain ⟨s, hs, hgap⟩ := exists_pos_frozen_sphere_energy_gap D
  obtain ⟨d₀, hd₀, hdisc₀⟩ := exists_pos_disc_area_gap hJ₀ (hL 0)
  obtain ⟨d₁, hd₁, hdisc₁⟩ := exists_pos_disc_area_gap hJ₀ (hL 1)
  refine ⟨min s (min d₀ d₁), lt_min hs (lt_min hd₀ hd₁), ?_⟩
  rintro (⟨t, u, hnc⟩ | ⟨b, u, hnc⟩)
  · exact (min_le_left _ _).trans (hgap t t.property u hnc)
  · have hnot : ¬ ∃ x, EqOn u.val (fun _ ↦ x) (closedBall 0 1) := by
      rintro ⟨x, hx⟩
      obtain ⟨z, w, hzw⟩ := hnc
      exact hzw ((hx z.property).trans (hx w.property).symm)
    fin_cases b
    · exact (min_le_right s _).trans ((min_le_left d₀ d₁).trans
        (hdisc₀ (u.val.smooth.of_le (by simp)) u.property u.val.boundary hnot))
    · exact (min_le_right s _).trans ((min_le_right d₀ d₁).trans
        (hdisc₁ (u.val.smooth.of_le (by simp)) u.property u.val.boundary hnot))

end JainFirst.StripCompactness
