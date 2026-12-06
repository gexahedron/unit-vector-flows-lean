module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueSmooth
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Compactified
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# N3: the literal preglue is continuous in the neck length on the compact square

Package N3 of `research/agents/stage_gluing/neck_continuity/PLAN.md` (§6): the frozen Prop
`OriginalConstructionContinuous G φ` (`NeckContinuity/Packages.lean`).

Fix axes `a` with the stage Hamiltonian (`exists_stageAxes`) and the threshold `N₀` and the jointly
smooth formula `Φ` of N3a (`literalPreglueJointlySmooth`). For `N ≥ N₀` and any ray of certificates
`m R` (`R ≥ N`), the map `(R, q) ↦ m R q` on `Ici N × Square` is continuous; currying
(`ContinuousMap.curry`) gives continuity of `R ↦ m R` in the compact-open topology, which is
uniform convergence on the compact square, both compactified ends included. The square is covered by
three closed bands of the compactified longitudinal coordinate `q.1`:

* **left** `q.1 ≤ stripParameter (-1)` (the end `chordStart` included): `m R q = u.map (lengthShift R
  q.1, q.2)` (`map_eq_left`, from the exterior clause of `FullPhysicalPreglue` and the end value);
  joint continuity of `lengthShift` (`continuous_lengthShift`);
* **right** `stripParameter 1 ≤ q.1`: `m R q = v.map (lengthShift (-R) q.1, q.2)` (`map_eq_right`);
* **middle** `stripParameter (-1) ≤ q.1 ≤ stripParameter 1`: `m R q` is the forward round flow at
  time `q.2` of the straightened point, whose raw coordinates are `Φ (R, (s, q.2))` with
  `s = finiteStripParameter q.1 ∈ [-1, 1]` (N3a); raw coordinates are an embedding of the sphere
  product (`isInducing_rawPoint`), and the flow is jointly continuous (`chordFlow_contMDiff`).

N1 (`OriginalConstructionUnique`) is not used: the three formulas hold for every certificate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter continuous_lengthShift)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## Raw coordinates -/

/-- The raw coordinates of a point of the sphere product are a topological embedding. -/
theorem isInducing_rawPoint (E : Type) :
    IsInducing (fun x : Dart E → UnitSphere ↦ fun d ↦ WithLp.ofLp (x d : Vec3)) := by
  have h : IsInducing (fun x : UnitSphere ↦ WithLp.ofLp (x : Vec3)) :=
    IsInducing.of_comp (by fun_prop) (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ)
      IsInducing.subtypeVal
  exact IsInducing.piMap (f := fun _ : Dart E ↦ fun x : UnitSphere ↦ WithLp.ofLp (x : Vec3))
    fun _ ↦ h

/-! ## The two exterior bands -/

/-- **Left band.** Left of `s = -1`, including the output end, the literal preglue is the
compactified translate of the left strip. -/
theorem map_eq_left {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) (q : ChordInterval × ChordInterval)
    (hq : (q.1 : ℝ) ≤ stripParameter (-1)) :
    m q = u.map (lengthShift R q.1, q.2) := by
  obtain ⟨q₁, q₂⟩ := q
  rcases Transport.chordInterval_cases q₁ with rfl | rfl | ⟨s', rfl⟩
  · rw [lengthShift_start]
    exact (hm.2.1 q₂).trans (u.atOutput q₂).symm
  · exfalso
    have h1 := (stripParameter_val_mem_Ioo (-1)).2
    change (1 : ℝ) ≤ stripParameter (-1) at hq
    linarith
  · have hs' : s' ≤ -1 := Transport.stripParameter_val_le.1 hq
    have h := hm.2.2.2.2.2.1 (s', (q₂ : ℝ)) q₂.2 hs'
    change m (stripParameter s', chordParameter (q₂ : ℝ)) =
      u.map (stripParameter (s' + R), chordParameter ((q₂ : ℝ) + 0)) at h
    rw [add_zero, Transport.chordParameter_val] at h
    rw [lengthShift_stripParameter]
    exact h

/-- **Right band.** Right of `s = 1`, including the input end, the literal preglue is the
compactified translate of the right strip. -/
theorem map_eq_right {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) (q : ChordInterval × ChordInterval)
    (hq : (stripParameter 1 : ℝ) ≤ q.1) :
    m q = v.map (lengthShift (-R) q.1, q.2) := by
  obtain ⟨q₁, q₂⟩ := q
  rcases Transport.chordInterval_cases q₁ with rfl | rfl | ⟨s', rfl⟩
  · exfalso
    have h1 := (stripParameter_val_mem_Ioo 1).1
    change (stripParameter 1 : ℝ) ≤ 0 at hq
    linarith
  · rw [lengthShift_finish]
    exact (hm.2.2.1 q₂).trans (v.atInput q₂).symm
  · have hs' : 1 ≤ s' := Transport.stripParameter_val_le.1 hq
    have h := hm.2.2.2.2.2.2.1 (s', (q₂ : ℝ)) q₂.2 hs'
    change m (stripParameter s', chordParameter (q₂ : ℝ)) =
      v.map (stripParameter (s' - R), chordParameter ((q₂ : ℝ) - 0)) at h
    rw [sub_zero, Transport.chordParameter_val, sub_eq_add_neg] at h
    rw [lengthShift_stripParameter]
    exact h

/-! ## The middle band -/

/-- A compactified longitudinal coordinate of the middle band is a strip coordinate in `[-1, 1]`. -/
theorem finiteStripParameter_middle {x : ChordInterval}
    (h₁ : (stripParameter (-1) : ℝ) ≤ x) (h₂ : (x : ℝ) ≤ stripParameter 1) :
    (x : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ stripParameter (finiteStripParameter x) = x ∧
      |finiteStripParameter x| ≤ 1 := by
  have hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(stripParameter_val_mem_Ioo (-1)).1.trans_le h₁, h₂.trans_lt (stripParameter_val_mem_Ioo 1).2⟩
  have he := stripParameter_finiteStripParameter x hx
  refine ⟨hx, he, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← he] at h₁
    exact Transport.stripParameter_val_le.1 h₁
  · rw [← he] at h₂
    exact Transport.stripParameter_val_le.1 h₂

/-! ## The frozen package statement -/

/-- **N3, `OriginalConstructionContinuous`.** From the threshold of N3a on, every ray of literal
preglues is continuous in the neck, in the compact-open topology of `C(Square, Pt)`. -/
theorem originalConstructionContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : OriginalConstructionContinuous G φ := by
  intro axes ε F aL P s input middle output u v
  obtain ⟨a, hH⟩ := exists_stageAxes G φ P s middle
  obtain ⟨N₀, Φ, hΦ, hEq⟩ := literalPreglueJointlySmooth G φ P s input middle output u v a hH
  refine ⟨N₀, fun N hN m hm ↦ ?_⟩
  -- the round flow of the axes `a`
  have hflow := chordFlow_contMDiff (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (mixedStageRoundData a)
    (TauCeti.SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E)))
  -- the three closed bands
  let SL : Set (Ici N × (ChordInterval × ChordInterval)) :=
    {p | (p.2.1 : ℝ) ≤ stripParameter (-1)}
  let SC : Set (Ici N × (ChordInterval × ChordInterval)) :=
    {p | (stripParameter (-1) : ℝ) ≤ p.2.1 ∧ (p.2.1 : ℝ) ≤ stripParameter 1}
  let SR : Set (Ici N × (ChordInterval × ChordInterval)) :=
    {p | (stripParameter 1 : ℝ) ≤ p.2.1}
  have hq₁ : Continuous fun p : Ici N × (ChordInterval × ChordInterval) ↦ (p.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hSL : IsClosed SL := isClosed_le hq₁ continuous_const
  have hSC : IsClosed SC := (isClosed_le continuous_const hq₁).inter (isClosed_le hq₁ continuous_const)
  have hSR : IsClosed SR := isClosed_le continuous_const hq₁
  have hcover : SL ∪ SC ∪ SR = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    by_cases h₁ : (p.2.1 : ℝ) ≤ stripParameter (-1)
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : (stripParameter 1 : ℝ) ≤ p.2.1
    · exact Or.inr h₂
    exact Or.inl (Or.inr ⟨(not_le.1 h₁).le, (not_le.1 h₂).le⟩)
  -- left band
  have hL : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦ m p.1.val p.2) SL := by
    have hc : Continuous fun p : Ici N × (ChordInterval × ChordInterval) ↦
        u.map (lengthShift p.1.val p.2.1, p.2.2) :=
      u.map.continuous.comp ((continuous_lengthShift.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    refine hc.continuousOn.congr fun p hp ↦ ?_
    exact map_eq_left G ((hm p.1.val p.1.2).physical G φ P) p.2 hp
  -- right band
  have hR : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦ m p.1.val p.2) SR := by
    have hc : Continuous fun p : Ici N × (ChordInterval × ChordInterval) ↦
        v.map (lengthShift (-p.1.val) p.2.1, p.2.2) :=
      v.map.continuous.comp ((continuous_lengthShift.comp
        ((continuous_subtype_val.comp continuous_fst).neg.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    refine hc.continuousOn.congr fun p hp ↦ ?_
    exact map_eq_right G ((hm p.1.val p.1.2).physical G φ P) p.2 hp
  -- middle band: the straightened point
  have hS : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦
      chordFlow (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
        (mixedStageRoundData a) (p.2.2 : ℝ) 0 (m p.1.val p.2)) SC := by
    refine (isInducing_rawPoint E).continuousOn_iff.2 ?_
    have hpar : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦
        (p.1.val, (finiteStripParameter (p.2.1 : ℝ), (p.2.2 : ℝ)))) SC :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
        (((contDiffOn_finiteStripParameter (n := 0)).continuousOn.comp hq₁.continuousOn
          (show MapsTo (fun p : Ici N × (ChordInterval × ChordInterval) ↦ (p.2.1 : ℝ)) SC
            (Ioo (0 : ℝ) 1) from fun p hp ↦ (finiteStripParameter_middle hp.1 hp.2).1)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn)
    have hmaps : MapsTo (fun p : Ici N × (ChordInterval × ChordInterval) ↦
        (p.1.val, (finiteStripParameter (p.2.1 : ℝ), (p.2.2 : ℝ)))) SC
        (Ici N₀ ×ˢ {z : ℝ × ℝ | z ∈ Floer.closedStrip ∧ |z.1| ≤ 2}) := fun p hp ↦
      ⟨hN.trans p.1.2, p.2.2.2,
        (finiteStripParameter_middle hp.1 hp.2).2.2.trans (by norm_num)⟩
    refine (hΦ.continuousOn.comp hpar hmaps).congr fun p hp ↦ ?_
    obtain ⟨-, he, habs⟩ := finiteStripParameter_middle hp.1 hp.2
    have h := hEq p.1.val (hN.trans p.1.2) (m p.1.val) (hm p.1.val p.1.2)
      (finiteStripParameter (p.2.1 : ℝ), (p.2.2 : ℝ)) p.2.2.2 (habs.trans (by norm_num))
    refine Eq.trans ?_ h
    change (fun d ↦ WithLp.ofLp (chordFlow (I := sphereProductModel (Dart E))
        (M := Dart E → UnitSphere) (mixedStageRoundData a) (p.2.2 : ℝ) 0 (m p.1.val p.2) d :
          Vec3)) =
      fun d ↦ WithLp.ofLp (chordFlow (I := sphereProductModel (Dart E))
        (M := Dart E → UnitSphere) (mixedStageRoundData a)
          ((chordParameter (p.2.2 : ℝ) : ChordInterval) : ℝ) 0
          (m p.1.val (stripParameter (finiteStripParameter (p.2.1 : ℝ)),
            chordParameter (p.2.2 : ℝ))) d : Vec3)
    rw [he, Transport.chordParameter_val]
  -- middle band: the literal preglue is the forward flow of the straightened point
  have hC : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦ m p.1.val p.2) SC := by
    have hc : ContinuousOn (fun p : Ici N × (ChordInterval × ChordInterval) ↦
        chordFlow (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
          (mixedStageRoundData a) 0 (p.2.2 : ℝ)
          (chordFlow (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
            (mixedStageRoundData a) (p.2.2 : ℝ) 0 (m p.1.val p.2))) SC :=
      hflow.continuous.comp_continuousOn
        ((continuous_const.prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).continuousOn.prodMk hS)
    refine hc.congr fun p _ ↦ ?_
    dsimp only
    rw [chordFlow_trans (mixedStageRoundData a)
      (TauCeti.SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))),
      chordFlow_self]
  -- the joint map
  have hF : Continuous fun p : Ici N × (ChordInterval × ChordInterval) ↦ m p.1.val p.2 := by
    rw [← continuousOn_univ, ← hcover]
    exact (hL.union_of_isClosed hC hSL hSC).union_of_isClosed hR (hSL.union hSC) hSR
  have hcurry : (fun R : Ici N ↦ m R.val) = ⇑(ContinuousMap.curry ⟨_, hF⟩) := by
    funext R
    ext q
    rfl
  rw [hcurry]
  exact ContinuousMap.continuous _

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
