module

public import JainFirst.Floer.OneNodeHamiltonianModel
public import JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.OneNodeHamiltonianPatches
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
# First-input Hamiltonian sewing and compact component agreement

The actual positive parent has each fixed component coefficient on the
entire corresponding patch. Those same coefficients extend over the nodal
parameter and give the literal witnesses used by `SewingCompatible`.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

theorem pathStripData_pairData (G : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O) :
    pathStripData G.pairData X = G.stripDataAtEnd X := by
  unfold pathStripData FloerGeometry.stripDataAtEnd
  rfl

/-- The two fixed triangles and their positive parent agree in the actual patch
coordinates, on all of each patch's region. -/
theorem oneNodeParentPolygonData_patch_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 2) {z : ℂ}
    (hz : (u, z) ∈ (oneNodeSewingPatch X Y i).region) (x : M) (v : ℂ) :
    let C := oneNodeSewingPatch X Y i
    let Q := oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ u hu
    let T := oneNodeTrianglePolygonData P (![X, Y] i) J hJ
    Q.hamiltonianForm (C.embed u z) x (fderivWithin ℝ (C.embed u) (C.componentDomain u).surface z v) =
      T.hamiltonianForm z x v := by
  dsimp only
  let D := pathStripData P X 1
  let N := oneNodeNeckPolygonData D
  let R := oneNodeTrianglePolygonData P X J hJ
  let S := oneNodeTrianglePolygonData P Y J hJ
  have hR (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
      R.hamiltonianForm z x = N.hamiltonianForm z x :=
    oneNodeTrianglePolygonData_input P X J hJ h x
  have hS (z : ℂ) (_ : z ∈ normalizedTriangle.surface)
      (h : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
      S.hamiltonianForm z x = N.hamiltonianForm z x := by
    have he := oneNodeTrianglePolygonData_output P Y J hJ h x
    rw [← oneNode_nodalPair_agrees P X Y hleft hright] at he
    exact he
  unfold oneNodeParentPolygonData
  rw [oneNodeRootLabels_parent, oneNodeChildLabels_parent X Y hleft hright]
  have he := oneNodeSewnPolygonData_patch_form X Y R S N D.hamiltonian
    (oneNodeNeckPolygonData_form D) hR hS J hJ u hu
    (oneNodeParentEndChart u hu) (oneNodeParentEndChart_separated u hu) i hz x v
  fin_cases i <;> exact he

private theorem oneNodeSewingPatch_eventually_compact (X Y : Fin 3 → O) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (h₀ : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) {F : Set ℂ} (hF : IsCompact F)
    (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, (seq k, z) ∈ (oneNodeSewingPatch X Y i).region := by
  let s : ℕ → ℝ := fun k ↦ scaleAt (seq k)
  have hs (k : ℕ) : 0 < s k := scaleAt_pos (hu k)
  have ht : Tendsto s atTop (𝓝 0) := oneNodeScale_tendsto_zero h₀
  have hcont := rootCoordinate_norm_continuousOn hFS
  fin_cases i
  · obtain ⟨δ, hδ, hmin⟩ := hF.exists_forall_le' hcont
      (fun z hz ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (inverseCayley_ne_a (hFS hz))))
    have ht' : Tendsto (fun k ↦ (2 * separation) * s k) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (2 * separation)
    filter_upwards [ht'.eventually (gt_mem_nhds hδ)] with k hk z hz
    change (seq k, z) ∈ rootRegion
    refine ⟨hFS hz, ?_⟩
    change 2 * separation * |s k| < ‖realOffset z‖
    rw [abs_of_pos (hs k)]
    exact hk.trans_le (hmin z hz)
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨w, _hw, hmax⟩ := hF.exists_isMaxOn hne hcont
    let B := ‖oneNodeRootCoordinate w‖
    have ht' : Tendsto (fun k ↦ s k * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using ht.mul_const B
    filter_upwards [ht'.eventually (gt_mem_nhds (half_pos separation_pos))] with k hk z hz
    have hsurf := hFS hz
    change (seq k, z) ∈ childRegion
    refine ⟨hsurf, ?_, ?_⟩
    · change |s k| * ‖realOffset z‖ < separation / 2
      rw [abs_of_pos (hs k)]
      exact (mul_le_mul_of_nonneg_left (hmax hz) (hs k).le).trans_lt hk
    · exact add_I_ne_zero_of_im_nonneg (affine_im_nonneg a (hs k).le
        (inverseCayley_im_nonneg hsurf.1 (contour_ne_one hsurf)))

/-- Canonical gauge pullback is eventually exact on each compact subset of either
component. The eventual quantifier is uniform in the target and tangent vector. -/
theorem oneNodeParentPolygonData_compact_form (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (h₀ : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) {F : Set ℂ}
    (hF : IsCompact F) (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ (x : M) (v : ℂ),
      (oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k)).hamiltonianForm
        ((oneNodeSewingGauge i (seq k)).toFun z) x
        (fderivWithin ℝ (oneNodeSewingGauge i (seq k)).toFun closedDisc z v) =
      (oneNodeTrianglePolygonData P (![X, Y] i) J hJ).hamiltonianForm z x v := by
  filter_upwards [oneNodeSewingPatch_eventually_compact X Y i seq hu h₀ hF hFS] with k hk z hz x v
  have h := oneNodeParentPolygonData_patch_form P X Y hleft hright J hJ (seq k) (hu k) i (hk z hz) x v
  dsimp only at h
  rw [patch_embed_eqOn_gauge X Y i (hu k) (hFS hz),
    patch_embed_differential X Y i (hu k) (hFS hz)] at h
  exact h

/-- The concrete assignment supplies all witnesses of the frozen first-input
sewing predicate for any ambient geometry realizing these polygon data. -/
theorem oneNodeSewingCompatible_of_data (G : Geometry (form := form) L)
    (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hT : ∀ i : Fin 2, G.polygonData 2 (![X, Y] i) normalizedTriangle =
      oneNodeTrianglePolygonData P (![X, Y] i) J hJ)
    (hQ : ∀ (u : SewingParameters 1 0) (hu : SewingPositive u),
      G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u) =
        oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ u hu)
    (i : Fin 2) : SewingCompatible G (oneNodeSewingPatch X Y i) := by
  let C := oneNodeSewingPatch X Y i
  let T := oneNodeTrianglePolygonData P (![X, Y] i) J hJ
  let S : Set ((SewingParameters 1 0 × ℂ) × M) := C.region ×ˢ univ
  let U := (𝓘(ℝ, SewingParameters 1 0 × ℂ)).prod I
  let Z : ((SewingParameters 1 0 × ℂ) × M) → ℂ × M := fun w ↦ (w.1.2, w.2)
  have hZ : ContMDiffOn U (𝓘(ℝ, ℂ).prod I) ∞ Z S := by
    have hs : ContDiff ℝ ∞ (Prod.snd : SewingParameters 1 0 × ℂ → ℂ) := contDiff_snd
    exact (hs.contMDiff.comp_contMDiffOn contMDiffOn_fst).prodMk contMDiffOn_snd
  have hm : MapsTo Z S (normalizedTriangle.surface ×ˢ univ) :=
    fun _ h ↦ ⟨oneNodeSewingPatch_region_surface X Y i h.1, mem_univ _⟩
  refine ⟨fun u ↦ T.hamiltonianReal u.2, fun u ↦ T.hamiltonianImag u.2, fun _ ↦ J,
    T.smoothReal.comp hZ hm, T.smoothImag.comp hZ hm,
    J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd, ?_, ?_, ?_⟩
  · intro u z hz hu
    have he (x : M) (v : ℂ) := oneNodeParentPolygonData_patch_form P X Y hleft hright J hJ u hu i hz x v
    refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
    · unfold sewingPullback
      change T.hamiltonianReal z x = oneForm (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)) _ _ x
      rw [hQ u hu]
      simpa only [oneForm, PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im,
        one_mul, zero_mul, add_zero] using (he x 1).symm
    · unfold sewingPullback
      change T.hamiltonianImag z x = oneForm (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)) _ _ x
      rw [hQ u hu]
      simpa only [oneForm, PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] using (he x Complex.I).symm
    · change J = (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)).complexStructure _
      rw [hQ u hu, oneNodeParentPolygonData_complexStructure]
  · intro u z _ _
    change (∀ x, T.hamiltonianReal z x = (G.polygonData 2 (![X, Y] i) normalizedTriangle).hamiltonianReal z x ∧
      T.hamiltonianImag z x = (G.polygonData 2 (![X, Y] i) normalizedTriangle).hamiltonianImag z x) ∧
      J = (G.polygonData 2 (![X, Y] i) normalizedTriangle).complexStructure z
    rw [hT i, oneNodeTrianglePolygonData_complexStructure]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, rfl⟩
  · intro u z hz hu
    have hregion := oneNodeSewingPatch_thin_subset_region X Y i hz
    refine ⟨fun v x ↦ ?_, ?_⟩
    · unfold sewingPullback
      change oneForm (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)) _ _ x =
        oneForm (G.polygonData 2 (![X, Y] i) normalizedTriangle) z v x
      rw [hQ u hu, hT i]
      simpa only [oneForm, PolygonData.hamiltonianForm_apply] using
        oneNodeParentPolygonData_patch_form P X Y hleft hright J hJ u hu i hregion x v
    · change (G.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain u)).complexStructure _ =
        (G.polygonData 2 (![X, Y] i) normalizedTriangle).complexStructure z
      rw [hQ u hu, hT i, oneNodeParentPolygonData_complexStructure, oneNodeTrianglePolygonData_complexStructure]

end JainFirst.NativeInterface.V2
