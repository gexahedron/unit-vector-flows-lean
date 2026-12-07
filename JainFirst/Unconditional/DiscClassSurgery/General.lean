module

public import JainFirst.Unconditional.DiscClassSurgery.Controls

/-!
# The class of native strips close to a disc-face preglue (general datum)

Setting of the published excision theorems `eventually_actualStrip_lowerDisc_class_eq_main_add_disc`
(`Floer/NativeStripBoundaryDiscMainComponent.lean`) and
`eventually_actualStrip_upperDisc_class_eq_main_add_disc`
(`Floer/NativeStripUpperDiscMainComponent.lean`), and of the published compactified preglue
`compactifiedMap hω d node hε` (`Native/NativeDiscFacePreglueCompactification.lean`).

**(C1)** For an attached disc `d` of a chord `x`, holomorphic for the structure frozen at the side
time, a node, scales `ε n > 0` tending to zero and native strips `g n : Strip A x x` whose
sup-distance on the compact square to `compactifiedMap hω d node (hε n)` tends to zero,
eventually the original class of `g n` is the class of the stationary strip at `x` plus the label
class of the attached disc (`eventually_lowerDisc_class_of_close`,
`eventually_upperDisc_class_of_close`). The only hypotheses besides the sequence data are the
structural hypotheses of the excision theorems (neighbourhood retracts, compact branes, symplectic
form, Lagrangian embedding of the side brane) and the holomorphicity of the disc; the four
geometric controls are proved in `Controls.lean`, with centres `node`, scales `ε n` and the disc
rotated so that its mark is `1`.

**(C2)** The uniform neighbourhood form, by contradiction from (C1)
(`exists_lowerDisc_class_nhd`, `exists_upperDisc_class_nhd`; general device
`exists_uniform_of_sequential`). The constants depend on the node.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- **Sequential to uniform.** If every sequence of objects whose maps are uniformly close to a
positive-scale family at scales tending to zero eventually has a property, then the property
holds for all objects uniformly close to the family at all small scales. -/
theorem exists_uniform_of_sequential {S X : Type*} [PseudoMetricSpace X]
    (map : S → Square → X) (pre : ∀ ε : ℝ, 0 < ε → Square → X) (Q : S → Prop)
    (hseq : ∀ (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) → ∀ g : ℕ → S,
      (∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p, dist (map (g n) p) (pre (ε n) (hε n) p) < η) →
      ∀ᶠ n in atTop, Q (g n)) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ → ∀ g : S,
      (∀ p, dist (map g p) (pre ε hε p) < r) → Q g := by
  by_contra hcon
  have key : ∀ n : ℕ, ∃ ε : ℝ, ∃ hε : 0 < ε, ε < 1 / ((n : ℝ) + 1) ∧ ∃ g : S,
      (∀ p, dist (map g p) (pre ε hε p) < 1 / ((n : ℝ) + 1)) ∧ ¬ Q g := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, 1 / ((n : ℝ) + 1),
      Nat.one_div_pos_of_nat, ?_⟩
    intro ε hε hεlt g hg
    by_contra hQ
    exact hn ⟨ε, hε, hεlt, g, hg, hQ⟩
  choose ε hε hεlt g hg hQ using key
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε n).le) (fun n ↦ (hεlt n).le) hlim
  have hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
      dist (map (g n) p) (pre (ε n) (hε n) p) < η := by
    intro η hη
    filter_upwards [hlim.eventually_lt_const hη] with n hn p
    exact (hg n p).trans hn
  obtain ⟨n, hn⟩ := (hseq ε hε hε₀ g hclose).exists
  exact hQ n hn

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁}

/-- **(C1), lower side.** Native strips uniformly close on the compact square to the preglues of a
lower attached disc at scales tending to zero eventually have class = stationary class + lower
label class of the disc. -/
theorem eventually_lowerDisc_class_of_close [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (d : AttachedDisc x false)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime false)))
    (node : ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip A x x)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p) (compactifiedMap hω.isNondegenerate d node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass =
      (chordStationaryStrip A x).polygonClass + lowerNativeDiscLabelClass L₀ L₁ d.disc.relClass := by
  let d' : HolomorphicDisc IM L₀ (A.complexStructure.freezeSmooth 0) :=
    ⟨rotatedDisc d, rotatedDisc_isHolomorphic d hd⟩
  have hd'1 : d'.val 1 = x.val (sideEndpoint false) := rotatedDisc_one d
  have hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (g n).complexMap ∘ StripCompactness.boundaryAffine false node (ε n))
      (fun z ↦ d'.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    have h := tendstoLocallyUniformlyOn_rescaled hω.isNondegenerate d node hε hε₀
      (fun n ↦ (g n).map) hclose
    simp only [complexMap_comp_boundaryAffine]
    exact h
  have hNode : (chordStationaryStrip A x).map (stripParameter node, 0) = d'.val 1 :=
    chordStationaryStrip_node d node
  have hAway : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter node, 0) →
        dist ((g n).map z) ((chordStationaryStrip A x).map z) < η :=
    eventually_dist_chord_lt_of_away hω.isNondegenerate d node hε hε₀ (fun n ↦ (g n).map) hclose
  have hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ nativeLowerDiscExterior node (ε n) R₀,
        dist z (stripParameter node, 0) < ρ → dist ((g n).map z) (d'.val 1) < η := by
    intro η hη
    obtain ⟨ρ, hρ, R₀, hR₀, hN⟩ :=
      exists_neck_control hω.isNondegenerate d node hε (fun n ↦ (g n).map) hclose η hη
    refine ⟨ρ, hρ, R₀, hR₀, ?_⟩
    filter_upwards [hN, eventually_mul_lt hε₀ R₀ one_pos] with n hn hle z hz hzρ
    rw [hd'1]
    exact hn z (nativeLowerDiscExterior_subset_sideExterior (mul_pos (hε n) hR₀).le hle.le hz) hzρ
  have hMain := eventually_actualStrip_lowerDisc_class_eq_main_add_disc ret hCompact₀ hCompact₁
    hω hj hL g (chordStationaryStrip A x) d' (fun _ ↦ node) ε tendsto_const_nhds hε hε₀
    hConv hNode hAway hNeck
  have hcls : (d'.val.relClass : DiscClass L₀) = d.disc.relClass := rotatedDisc_relClass d
  filter_upwards [hMain] with n hn
  rw [hn, hcls]

/-- **(C1), upper side.** Native strips uniformly close on the compact square to the preglues of
an upper attached disc at scales tending to zero eventually have class = stationary class + upper
label class of the disc. -/
theorem eventually_upperDisc_class_of_close [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (d : AttachedDisc x true)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime true)))
    (node : ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip A x x)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p) (compactifiedMap hω.isNondegenerate d node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass =
      (chordStationaryStrip A x).polygonClass + upperNativeDiscLabelClass L₀ L₁ d.disc.relClass := by
  let d' : HolomorphicDisc IM L₁ (A.complexStructure.freezeSmooth 1) :=
    ⟨rotatedDisc d, rotatedDisc_isHolomorphic d hd⟩
  have hd'1 : d'.val 1 = x.val (sideEndpoint true) := rotatedDisc_one d
  have hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (g n).complexMap ∘ StripCompactness.boundaryAffine true node (ε n))
      (fun z ↦ d'.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    have h := tendstoLocallyUniformlyOn_rescaled hω.isNondegenerate d node hε hε₀
      (fun n ↦ (g n).map) hclose
    simp only [complexMap_comp_boundaryAffine]
    exact h
  have hNode : (chordStationaryStrip A x).map (stripParameter node, 1) = d'.val 1 :=
    chordStationaryStrip_node d node
  have hAway : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter node, 1) →
        dist ((g n).map z) ((chordStationaryStrip A x).map z) < η :=
    eventually_dist_chord_lt_of_away hω.isNondegenerate d node hε hε₀ (fun n ↦ (g n).map) hclose
  have hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ nativeUpperDiscExterior node (ε n) R₀,
        dist z (stripParameter node, 1) < ρ → dist ((g n).map z) (d'.val 1) < η := by
    intro η hη
    obtain ⟨ρ, hρ, R₀, hR₀, hN⟩ :=
      exists_neck_control hω.isNondegenerate d node hε (fun n ↦ (g n).map) hclose η hη
    refine ⟨ρ, hρ, R₀, hR₀, ?_⟩
    filter_upwards [hN, eventually_mul_lt hε₀ R₀ one_pos] with n hn hle z hz hzρ
    rw [hd'1]
    exact hn z (nativeUpperDiscExterior_subset_sideExterior (mul_pos (hε n) hR₀).le hle.le hz) hzρ
  have hMain := eventually_actualStrip_upperDisc_class_eq_main_add_disc ret hCompact₀ hCompact₁
    hω hj hL g (chordStationaryStrip A x) d' (fun _ ↦ node) ε tendsto_const_nhds hε hε₀
    hConv hNode hAway hNeck
  have hcls : (d'.val.relClass : DiscClass L₁) = d.disc.relClass := rotatedDisc_relClass d
  filter_upwards [hMain] with n hn
  rw [hn, hcls]

/-- **(C2), lower side.** The uniform neighbourhood form of (C1): there are `ε₁, r > 0` such that
every native strip within `r` of the preglue at any scale `ε < ε₁` has the class identity. -/
theorem exists_lowerDisc_class_nhd [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (d : AttachedDisc x false)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime false)))
    (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ → ∀ g : Strip A x x,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (compactifiedMap hω.isNondegenerate d node hε p) < r) →
      g.polygonClass =
        (chordStationaryStrip A x).polygonClass + lowerNativeDiscLabelClass L₀ L₁ d.disc.relClass :=
  exists_uniform_of_sequential (fun g : Strip A x x ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(compactifiedMap hω.isNondegenerate d node hε))
    (fun g ↦ g.polygonClass =
      (chordStationaryStrip A x).polygonClass + lowerNativeDiscLabelClass L₀ L₁ d.disc.relClass)
    (fun ε hε hε₀ g hclose ↦ eventually_lowerDisc_class_of_close ret hCompact₀ hCompact₁ hω hj hL
      d hd node ε hε hε₀ g hclose)

/-- **(C2), upper side.** -/
theorem exists_upperDisc_class_nhd [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (d : AttachedDisc x true)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime true)))
    (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ → ∀ g : Strip A x x,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (compactifiedMap hω.isNondegenerate d node hε p) < r) →
      g.polygonClass =
        (chordStationaryStrip A x).polygonClass + upperNativeDiscLabelClass L₀ L₁ d.disc.relClass :=
  exists_uniform_of_sequential (fun g : Strip A x x ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(compactifiedMap hω.isNondegenerate d node hε))
    (fun g ↦ g.polygonClass =
      (chordStationaryStrip A x).polygonClass + upperNativeDiscLabelClass L₀ L₁ d.disc.relClass)
    (fun ε hε hε₀ g hclose ↦ eventually_upperDisc_class_of_close ret hCompact₀ hCompact₁ hω hj hL
      d hd node ε hε hε₀ g hclose)

end JainFirst.Unconditional.DiscClassSurgery
