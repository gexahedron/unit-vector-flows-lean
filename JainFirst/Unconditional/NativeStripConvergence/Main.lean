module

public import JainFirst.Unconditional.NativeStripConvergence.Centres
public import JainFirst.Unconditional.NativeStripConvergence.Reparametrization
public import JainFirst.Unconditional.Gluing.M1Reduction
public import JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.StripCompactnessRescaling

/-!
# Native strip convergence, G4: the chain-building reading

Input of the action `collar-coverage--native-strip-convergence`; the reading at the published building of a
broken face is in `FaceReading`, `Dictionary` and `Carriers`.

* `exists_centres_of_fullConverges` **(T2)**: native convergence `FullConverges` of unary
  configurations to the class of the chain building gives the centres, their separation, uniform
  convergence of every translated level on compact subsets of the closed strip, energy and class.
* `stripBrokenConverges_of_fullConverges` **(T3, strip form)**: for two levels, the native strips
  of the configurations (`unaryConfigurationStrip`, the published identification of unary
  configurations with strips) converge at strip level (`StripBrokenConverges`) to the strips of
  the two levels.
* `moduliBrokenConverges_of_fullConverges` **(T3, moduli form)**: the images of the moduli points
  under the published homeomorphism `unaryConfigurationModuliHomeomorph` satisfy
  `ModuliBrokenConverges`, through the nonstationary strips of the configurations.

Hypotheses besides the chain, the sequence and its convergence: `[CompactSpace M]` and
`TwoPointCharts I M` (the values of the extended charts outside their sources are unconstrained,
so chartwise native convergence alone does not give convergence in `M`), and
`a ≠ b ∨ (y 0).val ≠ (y (Fin.last (N + 1))).val` (otherwise the external ends of native
convergence may be matched in the swapped order). The `_of_ne` corollaries take `a ≠ b`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.StripCompactness JainFirst.Floer.UnaryStrip
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- **(T2) The quotient reading.** Native convergence of unary configurations to the class of the
chain building of the levels `v` gives centres with separation, uniform convergence of every
translated level on compact subsets of the closed strip, energy convergence and the eventual
class. -/
theorem exists_centres_of_fullConverges [CompactSpace M] (hTP : TwoPointCharts I M)
    (hU : UnaryComponentStable D J) {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (hend : a ≠ b ∨ (y 0).val ≠ (y (Fin.last (N + 1))).val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU y v))) :
    ∃ c : Fin (N + 1) → ℕ → ℝ,
      (∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop) ∧
      (∀ i, ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
        TendstoUniformlyOn (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c i m))
          (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0) atTop K) ∧
      Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
        (𝓝 (∑ i, (v i).val.2.solution.energy)) ∧
      (∀ᶠ m in atTop,
        D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
          ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :=
  exists_centres hTP (chainGaugeData_of_fullConverges hU y v u h) hend

/-- The real-pair point of the closed strip as a complex number. -/
private def toC (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private theorem toC_re (z : ℝ × ℝ) : (toC z).re = z.1 := by simp [toC]

private theorem toC_im (z : ℝ × ℝ) : (toC z).im = z.2 := by simp [toC]

private theorem continuous_toC : Continuous toC := by
  unfold toC
  fun_prop

/-- Uniform convergence of a translated level, read on the real closed strip. -/
private theorem tendstoUniformlyOn_stripMap {sol : ℕ → ℂ → M} {dseq : ℕ → PolygonDomain 1}
    {c : ℕ → ℝ} {sol₀ : ℂ → M} {d₀ : PolygonDomain 1}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      TendstoUniformlyOn (fun m ↦ levelStripMap (sol m) (dseq m) (c m)) (levelStripMap sol₀ d₀ 0)
        atTop K)
    {w : ℕ → C(ChordInterval × ChordInterval, M)} {w₀ : C(ChordInterval × ChordInterval, M)}
    (hw : ∀ m, EqOn (stripMap (w m)) (sol m ∘ unaryFullStripChart (dseq m)) closedStrip)
    (hw₀ : EqOn (stripMap w₀) (sol₀ ∘ unaryFullStripChart d₀) closedStrip)
    {cc : ℕ → ℝ} (hcc : ∀ m, cc m = c m)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ closedStrip) :
    TendstoUniformlyOn (fun m z ↦ stripMap (w m) (z + (cc m, 0))) (stripMap w₀) atTop K := by
  have hK' : toC '' K ⊆ complexStrip := by
    rintro _ ⟨z, hz, rfl⟩
    change (toC z).im ∈ Icc (0 : ℝ) 1
    rw [toC_im]
    exact hKS hz
  have h1 := ((h _ (hK.image continuous_toC) hK').comp toC).mono (subset_preimage_image toC K)
  refine (h1.congr (Eventually.of_forall fun m z hz ↦ ?_)).congr_right fun z hz ↦ ?_
  · have hz' : z + (cc m, 0) ∈ closedStrip := by
      change (z + (cc m, 0)).2 ∈ Icc (0 : ℝ) 1
      simpa using hKS hz
    rw [hw m hz', Function.comp_apply, Function.comp_apply, levelStripMap, toC_re, toC_im, hcc]
    congr 2
    ext <;> simp
  · rw [hw₀ (hKS hz), Function.comp_apply, Function.comp_apply, levelStripMap, toC_re, toC_im,
      add_zero]

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

/-- **(T3, strip form: the chain-building reading, input of the action).** For a two-level chain `y 0 ← y 1 ← y 2` (level `0`:
`v 0 : y 1 → y 0`, level `1`: `v 1 : y 2 → y 1`), a sequence of unary configurations
`u m : y 2 → y 0` converging natively to the class of the chain building has native strips that
converge at strip level to the pair of strips of the levels: `v 0` is approached at `c - σ`,
`v 1` at `c + σ`, `σ → ∞`, and the energies converge. -/
theorem stripBrokenConverges_of_fullConverges [CompactSpace M] (hTP : TwoPointCharts I M)
    (hU : UnaryComponentStable D J) (y : Fin 3 → D.Generators a b)
    (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (hend : a ≠ b ∨ (y 0).val ≠ (y 2).val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b (y 2) (y 0) hData (u m)).val)
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val := by
  obtain ⟨c, hsep, hconv, henergy, -⟩ :=
    exists_centres_of_fullConverges hTP hU (N := 1) y v u hend h
  refine ⟨fun m ↦ (c 0 m + c 1 m) / 2, fun m ↦ (c 1 m - c 0 m) / 2, ?_, fun K hK hKS ↦ ⟨?_, ?_⟩,
    ?_⟩
  · exact (hsep 0).atTop_div_const two_pos
  · exact tendstoUniformlyOn_stripMap (hconv 0)
      (fun m ↦ (unaryConfigurationStrip_readback D a b (y 2) (y 0) hData (u m)).2.2.2)
      (unaryConfigurationStrip_readback D a b (y 1) (y 0) hData (v 0)).2.2.2
      (fun m ↦ by ring) K hK hKS
  · exact tendstoUniformlyOn_stripMap (hconv 1)
      (fun m ↦ (unaryConfigurationStrip_readback D a b (y 2) (y 0) hData (u m)).2.2.2)
      (unaryConfigurationStrip_readback D a b (y 2) (y 1) hData (v 1)).2.2.2
      (fun m ↦ by ring) K hK hKS
  · rw [(unaryConfigurationStrip_readback D a b (y 1) (y 0) hData (v 0)).2.1,
      (unaryConfigurationStrip_readback D a b (y 2) (y 1) hData (v 1)).2.1]
    rw [Fin.sum_univ_two] at henergy
    refine henergy.congr fun m ↦ ?_
    exact ((unaryConfigurationStrip_readback D a b (y 2) (y 0) hData (u m)).2.1).symm

/-- The strip point of the native strip of a configuration is the image of its moduli point under
the published homeomorphism. -/
theorem stripPoint_unaryConfigurationStrip (input output : D.Generators a b)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (w : D.Configurations ![a, b] (unaryInputs D a b input) output) :
    NativeInterface.V2.stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData w) =
      unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b input) output w) := by
  change _ = unaryConfigurationModuliMap D a b input output hData
    (moduliPoint D ![a, b] (unaryInputs D a b input) output w)
  unfold unaryConfigurationModuliMap moduliPoint NativeInterface.V2.stripPoint
  rfl

/-- **(T3, moduli form).** The images under the published homeomorphism
`unaryConfigurationModuliHomeomorph` of the moduli points of a sequence converging natively to the
class of the two-level chain building converge to the pair of strips of the levels
(`ModuliBrokenConverges`), through the nonstationary native strips of the configurations. -/
theorem moduliBrokenConverges_of_fullConverges [CompactSpace M] (hTP : TwoPointCharts I M)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) (y : Fin 3 → D.Generators a b) (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (hend : a ≠ b ∨ (y 0).val ≠ (y 2).val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    ModuliBrokenConverges (D.pairData a b)
      (fun m ↦ unaryConfigurationModuliHomeomorph D a b (y 2) (y 0) hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b (y 2)) (y 0) (u m)))
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  ⟨fun m ↦ unaryConfigurationStrip D a b (y 2) (y 0) hData (u m),
    fun m ↦ stripPoint_unaryConfigurationStrip hData (y 2) (y 0) d hLa hLb (u m),
    stripBrokenConverges_of_fullConverges hData hTP hU y v u hend h⟩

/-- **(T3, strip form) for distinct labels.** -/
theorem stripBrokenConverges_of_fullConverges_of_ne [CompactSpace M] (hTP : TwoPointCharts I M)
    (hab : a ≠ b) (hU : UnaryComponentStable D J) (y : Fin 3 → D.Generators a b)
    (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b (y 2) (y 0) hData (u m)).val)
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  stripBrokenConverges_of_fullConverges hData hTP hU y v u (Or.inl hab) h

/-- **(T3, moduli form) for distinct labels.** -/
theorem moduliBrokenConverges_of_fullConverges_of_ne [CompactSpace M] (hTP : TwoPointCharts I M)
    (hab : a ≠ b) (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) (y : Fin 3 → D.Generators a b) (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    ModuliBrokenConverges (D.pairData a b)
      (fun m ↦ unaryConfigurationModuliHomeomorph D a b (y 2) (y 0) hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b (y 2)) (y 0) (u m)))
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  moduliBrokenConverges_of_fullConverges hData hTP hU d hLa hLb y v u (Or.inl hab) h

/-- **(T2) for distinct labels.** -/
theorem exists_centres_of_fullConverges_of_ne [CompactSpace M] (hTP : TwoPointCharts I M)
    (hab : a ≠ b) (hU : UnaryComponentStable D J) {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU y v))) :
    ∃ c : Fin (N + 1) → ℕ → ℝ,
      (∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop) ∧
      (∀ i, ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
        TendstoUniformlyOn (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c i m))
          (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0) atTop K) ∧
      Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
        (𝓝 (∑ i, (v i).val.2.solution.energy)) ∧
      (∀ᶠ m in atTop,
        D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
          ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :=
  exists_centres_of_fullConverges hTP hU y v u (Or.inl hab) h

end JainFirst.Unconditional.NativeStripConvergence
