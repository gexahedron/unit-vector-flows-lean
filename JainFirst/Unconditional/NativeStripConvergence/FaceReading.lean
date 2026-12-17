module

public import JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Floer.StripTopologyCore

/-!
# Native strip convergence, F2 and F3: the reading at the building of a unary positive face

Blueprint action `collar-coverage--native-strip-convergence` (targets F2, F3 of Agent F).

* `stripBrokenConverges_of_translate`, `moduliBrokenConverges_of_stripPoint_eq` **(F3)**:
  strip-level broken convergence `StripBrokenConverges A w u v`, and its moduli form
  `ModuliBrokenConverges A s u v`, are unchanged when `u`, `v` are replaced by translates (strips
  with the same class in the native translation quotient): the centres are shifted by the mean of
  the two translations and the shifts by half their difference; the energies are equal
  (`Strip.energy_eq_of_translation`). No published lemma of this kind exists.
* `stripBrokenConverges_of_fullConverges_unaryFace`,
  `moduliBrokenConverges_of_fullConverges_unaryFace` **(F2)**: native convergence `FullConverges`
  of unary configurations to the published face building `positiveFaceBuilding … (unaryFace mid p
  q)` gives strip-level convergence of their native strips (`StripBrokenConverges`, witnesses
  `unaryConfigurationStrip (u m)`, whose class is the `m`-th configuration), and the moduli form,
  to ANY pair of nonstationary strips `(u', v')` whose classes are the images of the two
  components under the published homeomorphism `unaryConfigurationModuliHomeomorph`: `u'` (first,
  `mid → output`, approached at `c - σ`) is the outer component `q`, `v'` (second,
  `input → mid`, at `c + σ`) is the inner component `p`. This is the order of
  `StripBrokenConverges A w u v` / `ModuliBrokenConverges A s u v` and of
  `Gluing.gluingAtFace_of_stripGluing` (`u : Strip A middle output`, `v : Strip A input middle`).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Translation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- Uniform convergence on compact subsets of the closed strip survives a longitudinal shift of
the variable. -/
theorem tendstoUniformlyOn_shift {F G : ℕ → ℝ × ℝ → M} {f g : ℝ × ℝ → M} (α : ℝ)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip → TendstoUniformlyOn F f atTop K)
    (hG : ∀ m z, G m z = F m (z + (α, 0))) (hg : ∀ z ∈ closedStrip, g z = f (z + (α, 0)))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ closedStrip) :
    TendstoUniformlyOn G g atTop K := by
  have hK' : IsCompact ((fun z ↦ z + ((α, 0) : ℝ × ℝ)) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hKS' : (fun z ↦ z + ((α, 0) : ℝ × ℝ)) '' K ⊆ closedStrip := by
    rintro _ ⟨z, hz, rfl⟩
    change (z + ((α, 0) : ℝ × ℝ)).2 ∈ Icc (0 : ℝ) 1
    simpa using hKS hz
  have h1 := ((h _ hK' hKS').comp (fun z ↦ z + ((α, 0) : ℝ × ℝ))).mono
    (subset_preimage_image _ K)
  refine (h1.congr (Eventually.of_forall fun m z _ ↦ ?_)).congr_right fun z hz ↦ ?_
  · exact (hG m z).symm
  · exact (hg z (hKS hz)).symm

/-- A translate of a strip, read through `stripMap`. -/
theorem stripMap_translate {u u' : C(ChordInterval × ChordInterval, M)} {α : ℝ}
    (hu : ∀ (s : ℝ) (t : ChordInterval), u' (stripParameter s, t) = u (stripParameter (s + α), t))
    (z : ℝ × ℝ) : stripMap u' z = stripMap u (z + (α, 0)) := by
  simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero]
  exact hu z.1 _

/-- **(F3, strip form)** Strip-level broken convergence is unchanged when the two limit strips are
replaced by translates. -/
theorem stripBrokenConverges_of_translate {w : ℕ → Strip A input output}
    {u u' : Strip A middle output} {v v' : Strip A input middle}
    (h : StripBrokenConverges A w u v) (α β : ℝ)
    (hu : ∀ (s : ℝ) (t : ChordInterval),
      u'.map (stripParameter s, t) = u.map (stripParameter (s + α), t))
    (hv : ∀ (s : ℝ) (t : ChordInterval),
      v'.map (stripParameter s, t) = v.map (stripParameter (s + β), t)) :
    StripBrokenConverges A w u' v' := by
  obtain ⟨c, σ, hσ, hconv, hE⟩ := h
  refine ⟨fun m ↦ c m + (α + β) / 2, fun m ↦ σ m + (β - α) / 2,
    tendsto_atTop_add_const_right _ _ hσ, fun K hK hKS ↦ ⟨?_, ?_⟩, ?_⟩
  · refine tendstoUniformlyOn_shift α (fun K hK hKS ↦ (hconv K hK hKS).1) (fun m z ↦ ?_)
      (fun z _ ↦ stripMap_translate hu z) K hK hKS
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · refine tendstoUniformlyOn_shift β (fun K hK hKS ↦ (hconv K hK hKS).2) (fun m z ↦ ?_)
      (fun z _ ↦ stripMap_translate hv z) K hK hKS
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · rw [u'.energy_eq_of_translation u α hu, v'.energy_eq_of_translation v β hv]
    exact hE

/-- **(F3, strip form, quotient classes)** Strip-level broken convergence depends only on the
classes of the two nonstationary limit strips in the native translation quotient. -/
theorem stripBrokenConverges_of_stripPoint_eq {w : ℕ → Strip A input output}
    {u u' : {w : Strip A middle output // w.Nonstationary}}
    {v v' : {w : Strip A input middle // w.Nonstationary}}
    (h : StripBrokenConverges A w u.val v.val)
    (hu : stripPoint A middle output u' = stripPoint A middle output u)
    (hv : stripPoint A input middle v' = stripPoint A input middle v) :
    StripBrokenConverges A w u'.val v'.val := by
  unfold NativeInterface.V2.stripPoint at hu hv
  obtain ⟨α, hα⟩ := Quotient.exact hu
  obtain ⟨β, hβ⟩ := Quotient.exact hv
  exact stripBrokenConverges_of_translate h α β hα hβ

/-- **(F3, moduli form)** `ModuliBrokenConverges` depends only on the classes of the two
nonstationary limit strips in the native translation quotient. -/
theorem moduliBrokenConverges_of_stripPoint_eq {s : ℕ → StripModuli input output}
    {u u' : {w : Strip A middle output // w.Nonstationary}}
    {v v' : {w : Strip A input middle // w.Nonstationary}}
    (h : ModuliBrokenConverges A s u.val v.val)
    (hu : stripPoint A middle output u' = stripPoint A middle output u)
    (hv : stripPoint A input middle v' = stripPoint A input middle v) :
    ModuliBrokenConverges A s u'.val v'.val := by
  obtain ⟨w, hw, hc⟩ := h
  exact ⟨w, hw, stripBrokenConverges_of_stripPoint_eq hc hu hv⟩

end Translation

section Face

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

/-- **(F2, strip form, orbit representatives)** Native convergence of unary configurations to the
building of the unary face `unaryFace mid p q` gives strip-level convergence of their native
strips to the strips of the two orbit representatives: the outer one (`mid → output`) first, the
inner one (`input → mid`) second. -/
theorem stripBrokenConverges_of_fullConverges_unaryFace_orbitRep [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J) {input output : D.Generators a b}
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (hend : a ≠ b ∨ output.val ≠ input.val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b input) output u
      (positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val)
      (unaryConfigurationStrip D a b mid output hData (orbitRep D (rigidPoint D _ _ _ q))).val
      (unaryConfigurationStrip D a b input mid hData (orbitRep D (rigidPoint D _ _ _ p))).val := by
  rw [positiveFaceBuilding_unaryFace] at h
  exact stripBrokenConverges_of_fullConverges hData hTP hU ![output, mid, input] _ u hend h

/-- The class of the native strip of the orbit representative of a rigid point is the image of
the rigid point under the published homeomorphism. -/
theorem stripPoint_orbitRep (input output : D.Generators a b) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (q : D.Rigid ![a, b] (unaryInputs D a b input) output) :
    stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData (orbitRep D (rigidPoint D _ _ _ q))) =
      unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (rigidPoint D _ _ _ q) := by
  rw [stripPoint_unaryConfigurationStrip hData input output d hLa hLb, moduliPoint_orbitRep]

/-- **(F2, strip form)** Native convergence of unary configurations to the building of the unary
face `unaryFace mid p q` gives strip-level convergence of their native strips to every pair of
nonstationary strips `(u', v')` whose classes are the images of the outer component `q` and the
inner component `p` under the published homeomorphism. -/
theorem stripBrokenConverges_of_fullConverges_unaryFace [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) {input output : D.Generators a b}
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (u' : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v' : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu' : stripPoint (D.pairData a b) mid output u' =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv' : stripPoint (D.pairData a b) input mid v' =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p))
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (hend : a ≠ b ∨ output.val ≠ input.val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b input) output u
      (positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val) u'.val v'.val :=
  stripBrokenConverges_of_stripPoint_eq
    (stripBrokenConverges_of_fullConverges_unaryFace_orbitRep hData hTP hU mid p q u hend h)
    (hu'.trans (stripPoint_orbitRep hData mid output d hLa hLb q).symm)
    (hv'.trans (stripPoint_orbitRep hData input mid d hLa hLb p).symm)

/-- **(F2, moduli form)** The images under the published homeomorphism of the moduli points of a
sequence converging natively to the building of the unary face `unaryFace mid p q` converge, in
the sense of `ModuliBrokenConverges`, to every pair of nonstationary strips `(u', v')` whose
classes are the images of `q` and `p`; the nonstationary witnesses are the native strips of the
configurations. -/
theorem moduliBrokenConverges_of_fullConverges_unaryFace [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) {input output : D.Generators a b}
    (mid : D.Generators a b) (p : D.Rigid ![a, b] (unaryInputs D a b input) mid)
    (q : D.Rigid ![a, b] (unaryInputs D a b mid) output)
    (u' : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v' : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu' : stripPoint (D.pairData a b) mid output u' =
      unaryConfigurationModuliHomeomorph D a b mid output hData d hLa hLb (rigidPoint D _ _ _ q))
    (hv' : stripPoint (D.pairData a b) input mid v' =
      unaryConfigurationModuliHomeomorph D a b input mid hData d hLa hLb (rigidPoint D _ _ _ p))
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (hend : a ≠ b ∨ output.val ≠ input.val)
    (h : FullConverges D J ![a, b] (unaryInputs D a b input) output u
      (positiveFaceBuilding D J ![a, b] (unaryInputs D a b input) output hU (unaryFace mid p q))) :
    ModuliBrokenConverges (D.pairData a b)
      (fun m ↦ unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b input) output (u m))) u'.val v'.val :=
  ⟨fun m ↦ unaryConfigurationStrip D a b input output hData (u m),
    fun m ↦ stripPoint_unaryConfigurationStrip hData input output d hLa hLb (u m),
    stripBrokenConverges_of_fullConverges_unaryFace hData hTP hU d hLa hLb mid p q u' v' hu' hv' u
      hend h⟩

end Face

end JainFirst.Unconditional.NativeStripConvergence
