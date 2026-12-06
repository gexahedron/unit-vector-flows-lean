module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport
public import JainFirst.Unconditional.CylindricalAlignedMembers.Protection
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Member-independent final-frame decay rates from the retained frozen collar

A seed's quantitative Darboux witness can be restricted to a smaller radius
without changing its coercivity, spectral gap or decay rate. If a family is
identically the seed on one common open neighborhood of that endpoint, the
restricted witness transports to every member with exactly that same rate.
The last theorem uses the actual common frozen collar of the original end
family, not a separately selected datum or a weight chosen after `p`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalMemberRateTransport

open JainFirst.Analysis
open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationWeight
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

section General

variable {E H M N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ}
  {A B : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {out : Bool} {p : N₀} {q : N₁}

/-- Reuse the full original chord path after an exact Hamiltonian identity. -/
def chordOfHamiltonianEq (hH : B.hamiltonian = A.hamiltonian)
    {L₀ L₁ : Set M} (g : HamiltonianChord B L₀ L₁) : HamiltonianChord A L₀ L₁ :=
  ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [hH] using hv t ht⟩

/-- At zero-Hamiltonian ends, literal equality of the structure along the
whole original chord transfers the seed realization and its exact gap.
The original branes, full chord path and identity flow are unchanged. -/
theorem spectralRealization_of_sameHamiltonian_chordGerm
    (hH : B.hamiltonian = A.hamiltonian) {L₀ L₁ : Set M}
    (lower upper : BraneData I M) (g : HamiltonianChord B L₀ L₁) (gap : ℝ)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      B.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) =
        A.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)))
    (hSeed : EndSpectralRealization A lower upper (fun _ x ↦ x)
      (chordOfHamiltonianEq hH g) gap) :
    EndSpectralRealization B lower upper (fun _ x ↦ x) g gap := by
  obtain ⟨hConstant, frame, J₀, F₀, F₁, hFrame, hJ₀, hF₀, hF₁, hGap⟩ := hSeed
  refine ⟨hConstant, frame, J₀, F₀, F₁, hFrame, fun t ht v ↦ ?_, hF₀, hF₁, hGap⟩
  rw [hJ t ht]
  exact hJ₀ t ht v

/-- Readout equality needs only the actual tangent endomorphism at the
inverse chart point; the chart and its inverse are unchanged. -/
theorem endComplex_eq_of_tangent_eq
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (z : ℝ × BoundaryCoordinates n)
    (hJ : A.complexStructure.tangentEndomorphism (z.1, ψ.toOpenPartialHomeomorph.symm z.2) =
      B.complexStructure.tangentEndomorphism (z.1, ψ.toOpenPartialHomeomorph.symm z.2)) :
    cobordismFixedBoundary_endComplex A ψ z = cobordismFixedBoundary_endComplex B ψ z := by
  let e := ψ.toOpenPartialHomeomorph
  let x := e.symm z.2
  let L : TangentSpace I x →L[ℝ] BoundaryCoordinates n := mfderiv I 𝓘(ℝ, BoundaryCoordinates n) e x
  let R : BoundaryCoordinates n →L[ℝ] TangentSpace I x :=
    mfderiv 𝓘(ℝ, BoundaryCoordinates n) I e.symm z.2
  have h : (A.complexStructure.freezeSmooth z.1).toEndomorphism x =
      (B.complexStructure.freezeSmooth z.1).toEndomorphism x := by
    simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    apply ContinuousLinearMap.ext
    intro v
    change A.complexStructure.freeze z.1 x v = B.complexStructure.freeze z.1 x v
    rw [A.complexStructure.freeze_apply, B.complexStructure.freeze_apply]
    exact DFunLike.congr_fun hJ v
  change L.comp (((A.complexStructure.freezeSmooth z.1).toEndomorphism x).comp R) =
    L.comp (((B.complexStructure.freezeSmooth z.1).toEndomorphism x).comp R)
  exact congrArg (fun J : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L.comp (J.comp R)) h

/-- Restrict the spatial radius only. In particular neither `c` nor `γ`
changes, so the member-independent rate will be literally unchanged. -/
def restrictRadius (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ W.r) :
    ZeroHEndRateWitness n A j₀ j₁ out p q where
  ψ := W.ψ
  P₁ := W.P₁
  r := r
  c := W.c
  Mbound := W.Mbound
  γ := W.γ
  hx := W.hx
  hcenter := W.hcenter
  hr := hr
  hball := (ball_subset_ball hle).trans W.hball
  hdisj := W.hdisj
  hP₀ := W.hP₀
  hP₁ := W.hP₁
  hside₀ := W.hside₀
  hside₁ := W.hside₁
  hψ := W.hψ
  hc := W.hc
  hM := W.hM
  hco := fun z hz ↦ W.hco z ⟨hz.1,
    closedBall_subset_closedBall (by linarith : r / 2 ≤ W.r / 2) hz.2⟩
  hJbound := fun z hz ↦ W.hJbound z ⟨hz.1,
    closedBall_subset_closedBall (by linarith : r / 2 ≤ W.r / 2) hz.2⟩
  hGap := W.hGap

@[simp] theorem rate_restrictRadius (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ W.r) :
    (restrictRadius W hr hle).rate = W.rate := rfl

/-- Change only the datum when its genuine chart readout agrees on the
whole witness ball. No newly selected spectral gap or norm is introduced. -/
def retypeDatum (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    (hEq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : BoundaryCoordinates n) (W.r / 2),
      cobordismFixedBoundary_endComplex B W.ψ z =
        cobordismFixedBoundary_endComplex A W.ψ z) :
    ZeroHEndRateWitness n B j₀ j₁ out p q where
  ψ := W.ψ
  P₁ := W.P₁
  r := W.r
  c := W.c
  Mbound := W.Mbound
  γ := W.γ
  hx := W.hx
  hcenter := W.hcenter
  hr := W.hr
  hball := W.hball
  hdisj := W.hdisj
  hP₀ := W.hP₀
  hP₁ := W.hP₁
  hside₀ := W.hside₀
  hside₁ := W.hside₁
  hψ := W.hψ
  hc := W.hc
  hM := W.hM
  hco := by
    intro z hz w
    rw [hEq z hz]
    exact W.hco z hz w
  hJbound := by
    intro z hz
    rw [hEq z hz]
    exact W.hJbound z hz
  hGap := W.hGap

@[simp] theorem rate_retypeDatum (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    (hEq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : BoundaryCoordinates n) (W.r / 2),
      cobordismFixedBoundary_endComplex B W.ψ z =
        cobordismFixedBoundary_endComplex A W.ψ z) :
    (retypeDatum W hEq).rate = W.rate := rfl

/-- One spatially frozen open neighborhood makes the same seed rate work
for every datum of an arbitrary family. The common radius is chosen once,
before the family parameter; the rate is exactly that of the given seed. -/
theorem exists_uniformRate_of_common_frozen_neighborhood
    (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    {Λ : Type} (F : Λ → StripData form) (N : Set M)
    (hN : IsOpen N) (hxN : j₀ p ∈ N)
    (hFrozen : ∀ k (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ y ∈ N,
      (F k).complexStructure.tangentEndomorphism (t, y) =
        A.complexStructure.tangentEndomorphism (t, y)) :
    ∀ k : Λ, ∃ W' : ZeroHEndRateWitness n (F k) j₀ j₁ out p q,
      W'.rate = W.rate := by
  have hzero : (0 : BoundaryCoordinates n) ∈ W.ψ.target :=
    W.hcenter ▸ W.ψ.map_source W.hx
  have hback : W.ψ.symm 0 = j₀ p := by
    rw [← W.hcenter]
    exact W.ψ.left_inv W.hx
  have hpre : {z : BoundaryCoordinates n | W.ψ.symm z ∈ N} ∈ 𝓝 (0 : BoundaryCoordinates n) := by
    have hc : ContinuousAt W.ψ.symm (0 : BoundaryCoordinates n) :=
      W.ψ.toOpenPartialHomeomorph.symm.continuousAt hzero
    exact hc.preimage_mem_nhds (hN.mem_nhds (hback.symm ▸ hxN))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min W.r ε
  have hr : 0 < r := lt_min W.hr hε
  have hle : r ≤ W.r := min_le_left _ _
  let W₁ := restrictRadius W hr hle
  have hrε : r / 2 < ε := by dsimp [r]; linarith [min_le_right W.r ε]
  intro k
  have hEq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : BoundaryCoordinates n) (W₁.r / 2),
      cobordismFixedBoundary_endComplex (F k) W₁.ψ z =
        cobordismFixedBoundary_endComplex A W₁.ψ z := by
    intro z hz
    apply endComplex_eq_of_tangent_eq
    have hzN : W.ψ.symm z.2 ∈ N :=
      hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.2).trans_lt hrε))
    exact hFrozen k z.1 hz.1 (W.ψ.toOpenPartialHomeomorph.symm z.2) hzN
  exact ⟨retypeDatum W₁ hEq, rfl⟩

/-- A common closed variation locus missing the whole seed endpoint chord
provides the open frozen neighborhood uniformly in transverse time. -/
theorem exists_uniformRate_of_closed_frozen_set
    (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    {Λ : Type} (F : Λ → StripData form) (K : Set (ℝ × M))
    (hK : IsClosed K)
    (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, (t, j₀ p) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (F k).complexStructure.tangentEndomorphism z =
        A.complexStructure.tangentEndomorphism z) :
    ∀ k : Λ, ∃ W' : ZeroHEndRateWitness n (F k) j₀ j₁ out p q,
      W'.rate = W.rate := by
  have hProd : Icc (0 : ℝ) 1 ×ˢ ({j₀ p} : Set M) ⊆ Kᶜ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have he : y = j₀ p := mem_singleton_iff.mp hy
    subst y
    exact hAvoid t ht
  obtain ⟨T, N, _, hN, hTime, hPoint, hTube⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hK.isOpen_compl hProd
  apply exists_uniformRate_of_common_frozen_neighborhood W F N hN (hPoint (mem_singleton _))
  intro k t ht y hy
  exact hFrozen k (t, y) (hTube ⟨hTime ht, hy⟩)

end General

section ActualFinalMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  (Q : EndFamily hRef upper hUpper a U)

private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

private instance : IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- The actual final-frame members inherit the given seed endpoint rate
uniformly in the end parameter. The geometric witness is restricted inside
the original transported collar; its rate and both boundary embeddings are
unchanged. -/
theorem exists_uniformRate_finalEndMembers
    (hU : EndCollar G edge hRef upper hUpper hR a U)
    (i : Finset E × Bool)
    (g : EndChord G edge hR (originalHeightData hRef upper hUpper a i) i)
    {n : ℕ} {N₀ N₁ : Type} {j₀ : N₀ → (Dart E → UnitSphere)}
    {j₁ : N₁ → (Dart E → UnitSphere)} {out : Bool} {p : N₀} {q : N₁}
    (W : ZeroHEndRateWitness n (originalFinalData hRef upper hUpper a i) j₀ j₁ out p q)
    (hp : j₀ p = g.val chordFinish) :
    ∀ b : HilbertParameters,
      ∃ W' : ZeroHEndRateWitness n (supportFinalData Q b i) j₀ j₁ out p q,
        W'.rate = W.rate := by
  let N : Set (Dart E → UnitSphere) := {x | (0, x) ∈
    endFrozenNeighborhood (hRef := hRef) (upper := upper) (hUpper := hUpper) (a := a) (U := U)}
  have hN : IsOpen N := isOpen_endFrozenNeighborhood.preimage
    (continuous_const.prodMk continuous_id)
  have hxN : j₀ p ∈ N := by
    rw [hp]
    exact seedChord_finish_frozen G edge hR hU i g 0
  apply exists_uniformRate_of_common_frozen_neighborhood W
    (fun b ↦ supportFinalData Q b i) N hN hxN
  intro b t _ht y hy
  apply supportFinalData_eq_seed_of_collar Q b i t y
  exact interior_subset hy

end ActualFinalMembers

section ActualCylindricalMembers

open JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "Seed" s:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "Lower" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Upper" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

/-- The actual full cylindrical family inherits the given seed endpoint
rate jointly in the end and cylindrical parameters. Covers all outgoing
stages and exactly the required incoming stages, with unchanged embeddings,
weight and full chord paths. -/
theorem exists_uniformRate_cylindricalMembers
    (hU : EndCollar G edge hRef upper hUpper hR a U)
    (s : Finset E) (profile : ℝ → ℝ)
    (hProfile : profile = (WB).outgoingProfile ∨
      (profile = (WB).incomingProfile ∧ edge ∉ s))
    (g : HamiltonianChord (Seed s) (Lower profile) (Upper s))
    {n : ℕ} {N₀ N₁ : Type}
    {j₀ : N₀ → CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)}
    {j₁ : N₁ → CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)}
    {out : Bool} {p : N₀} {q : N₁}
    (W : ZeroHEndRateWitness n (Seed s) j₀ j₁ out p q)
    (hp : j₀ p = g.val chordStart) :
    ∀ (bEnd bCyl : HilbertParameters),
      ∃ W' : ZeroHEndRateWitness n (retainedData hQ T bEnd s bCyl) j₀ j₁ out p q,
        W'.rate = W.rate := by
  have hZero : ∀ t x, (Seed s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, (t, j₀ p) ∉ frozenSet hQ T s := by
    intro t _ht
    rw [hp]
    rcases hProfile with rfl | ⟨rfl, he⟩
    · exact outgoingChord_not_mem_frozenSet hQ T s hU (Seed s) hZero g t chordStart
    · exact incomingChord_not_mem_frozenSet hQ T s hU (Seed s) hZero he g t chordStart
  have hAll := exists_uniformRate_of_closed_frozen_set W
    (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ T k.1 s k.2)
    (frozenSet hQ T s) (frozenSet_isClosed hQ T s) hAvoid
    (fun k z hz ↦ retainedData_frozen_seed hQ T s k.1 k.2 z hz)
  exact fun bEnd bCyl ↦ hAll (bEnd, bCyl)

end ActualCylindricalMembers

end JainFirst.Pairwise.NativeCylindricalMemberRateTransport

/-- info: 'JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_of_common_frozen_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_of_common_frozen_neighborhood

/-- info: 'JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_finalEndMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_finalEndMembers

/-- info: 'JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_cylindricalMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalMemberRateTransport.exists_uniformRate_cylindricalMembers
