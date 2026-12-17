module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryRecoveredRegularityLabels
public import JainFirst.Pairwise.CobordismFixedBoundaryOrderedEndRegularityCover
public import JainFirst.Native.GluingConstantStrip
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import JainFirst.Analysis.SeparableHilbertParameters

/-!
# Package RR, generic part: residual selection on the sphere product (agent `irr`)

Port of the generic part of `Cross.residual_cross_of_atlas` (`CylindricalRegularity/Cross/Main.lean:96`) to a
zero-Hamiltonian family `B` of strip data on the sphere product (the final frames of the image ends,
`ImageEnd/Interfaces.lean`), with the physical sections in the form `SpherePhysicalSections` and the joint centres in
the form `ImageJointCentreAt`:

* strata: ordered pairs of labels of a finite type `C₀` whose points `start c` cover the start points of the chords
  of every member; a stratum is a parameter, two chords of that member starting at the two label points and a
  **nonstationary** strip between them (the joint centres are supplied for nonstationary strips);
* end jets: `SpherePhysicalSections.endReadouts` at the actual end points, moved to the label points by the chord
  identities of the strip and `chord_constant_of_zeroHamiltonian`;
* local bad sets: `exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels` around every
  stratum point (Fredholm section below the window, joint centre at margin `1`, isometric ambient inclusion
  `norm_mvfderiv_sphereProductInclusion`);
* global: `exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers`, and a dense Gδ is residual
  (`secondCountableTopology_hilbertParameters`).

Nothing about the image ends is used here; the instance is in `Residual/Main.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance residualExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "mid" => stripTransportMidpoint
local notation "Λ" => HilbertParameters

/-- One stratum of the Sard–Smale cover: a parameter, two chords of that member starting at the two prescribed
points, and a nonstationary strip between them. -/
private structure FinalStratum {E : Type} [Fintype E] {L₀ L₁ : Set (Dart E → UnitSphere)}
    (family : HilbertParameters → StripData (sphereProductForm (Dart E)))
    (endpoints : (Dart E → UnitSphere) × (Dart E → UnitSphere)) where
  param : HilbertParameters
  left : HamiltonianChord (family param) L₀ L₁
  right : HamiltonianChord (family param) L₀ L₁
  strip : Strip (family param) left right
  left_eq : left.val chordStart = endpoints.1
  right_eq : right.val chordStart = endpoints.2
  nonstationary : strip.Nonstationary

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "ι" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The ambient sphere-product inclusion is isometric on tangent vectors (the isometry input of the local bad
sets). -/
theorem norm_mvfderiv_cobordismFixedBoundary_sphereProductInclusion (x : Pt) (w : TangentSpace Iₛ x) :
    ‖mvfderiv Iₛ ι x w‖ = ‖tangentSpaceCastModel Iₛ x w‖ := by
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  exact norm_mvfderiv_sphereProductInclusion D x w

/-- **Package RR, generic form.** Let `B` be a zero-Hamiltonian family of strip data on the sphere product over the
separable Hilbert parameters, with boundary embeddings `j₀`, `j₁`, and let the start points of the chords of every
member lie among the points `start c` of a finite type of labels. Assume, for `0 < δ < η ≤ r`, that every strip of
every member has the physical sections at `(r, η)` and that every nonstationary strip with a Fredholm weighted
section at `δ` (centred at the strip) has a joint centre of the family, frozen off `K`. Then residually many
parameters `p` make every nonstationary strip of `B p` regular in a realized chart with the two embedding branes. -/
theorem residual_of_sphereAtlas
    (j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Pt) (j₁ : SmoothEmbedding I₁ Iₛ ∞ N₁ Pt)
    (K : Set (ℝ × Pt)) (B : Λ → StripData σ) (hZero : ∀ (p : Λ) (t : ℝ) (x : Pt), (B p).hamiltonian (t, x) = 0)
    {C₀ : Type} [Finite C₀] (start : C₀ → Pt)
    (hCover : ∀ (p : Λ) (g : HamiltonianChord (B p) (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))),
      ∃ c : C₀, start c = g.val chordStart)
    {δ r η : ℝ} (hδ : 0 < δ) (hδη : δ < η) (hηr : η ≤ r)
    (hSec : ∀ (p : Λ) {x y : HamiltonianChord (B p) (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))}
        (v : Strip (B p) x y), Nonempty (SpherePhysicalSections j₀ j₁ v r η))
    (hJC : ∀ (p : Λ) {x y : HamiltonianChord (B p) (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))}
        (v : Strip (B p) x y)
        (F : CobordismFixedBoundaryAmbientFrame ι v.map)
        (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) ι j₀ j₁ v.map
          F.matrix)
        (C : CobordismFixedBoundarySpatialSectionData (B p) T δ
          (cobordismFixedBoundaryTracePlanes (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) j₀ j₁ v.map F.frame
            v.atLower v.atUpper)),
        C.S.map 0 = v.map → C.sectionMap 0 = 0 → C.linearization.IsFredholm → v.Nonstationary →
        ImageJointCentreAt j₀ j₁ K B p v C) :
    ∀ᶠ p in residual Λ,
      ∀ {x y : HamiltonianChord (B p) (range (j₀ : N₀ → Pt)) (range (j₁ : N₁ → Pt))}
        (v : Strip (B p) x y), v.Nonstationary →
        ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) δ v := by
  classical
  let _ : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  have hr : 0 < r := hδ.trans (hδη.trans_le hηr)
  let X (d : C₀ × C₀) := FinalStratum (L₀ := range (j₀ : N₀ → Pt)) (L₁ := range (j₁ : N₁ → Pt)) B
    (start d.1, start d.2)
  let ends (d : C₀ × C₀) (out : Bool) : Pt := if out then start d.2 else start d.1
  let Reg (d : C₀ × C₀) (z : X d) : Prop := ActualStripStateRegular
    (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁) δ z.strip
  have hEndJ (d : C₀ × C₀) (z : X d) (out : Bool) :
      CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap z.strip.map) (ends d out) out r := by
    obtain ⟨Γ⟩ := hSec z.param z.strip
    cases out
    · have he : z.strip.map (chordFinish, mid) = start d.1 :=
        (z.strip.atInput mid).trans
          ((JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (B z.param)
            (hZero z.param) z.left mid).trans z.left_eq)
      change CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap z.strip.map) (start d.1) false r
      exact Eq.mp (congrArg (fun x : Pt ↦
        CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap z.strip.map) x false r) he)
        (Γ.endReadouts true)
    · have he : z.strip.map (chordStart, mid) = start d.2 :=
        (z.strip.atOutput mid).trans
          ((JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (B z.param)
            (hZero z.param) z.right mid).trans z.right_eq)
      change CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap z.strip.map) (start d.2) true r
      exact Eq.mp (congrArg (fun x : Pt ↦
        CobordismFixedBoundaryEndReadoutJets Iₛ (stripMap z.strip.map) x true r) he)
        (Γ.endReadouts false)
  have hLocal (d : C₀ × C₀) (z : X d) :
      ∃ (r₀ ε εw : ℝ) (Bad : Set Λ), 0 < r₀ ∧ 0 < ε ∧ 0 < εw ∧
        IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X d,
          ‖y.param - z.param‖ < r₀ → y.param ∉ Bad →
          let b : ℝ × ℝ → (D → Vec3) := fun w ↦ ι (stripMap y.strip.map w) - ι (stripMap z.strip.map w)
          (∀ w ∈ Floer.closedStrip, ‖b w‖ ≤ ε) →
          ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
            ‖hb.toLp (stripJet δ b)‖ < εw → Reg d y := by
    obtain ⟨Γ⟩ := hSec z.param z.strip
    obtain ⟨C, hC0, hS0, -, hFred⟩ := Γ.weighted δ hδ.le hδη
    obtain ⟨P₀, L, -, ⟨J⟩, hOnto⟩ :=
      hJC z.param z.strip Γ.frame Γ.tube C hC0 hS0 hFred z.nonstationary
    obtain ⟨Bd, hBd, hMat⟩ := Γ.matrixBound
    obtain ⟨ε, εw, r₀, Bad, hε, hεw, hr₀, hClosed, hThin, hApply⟩ :=
      exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels
        (rfl : range (j₀ : N₀ → Pt) = range (j₀ : N₀ → Pt))
        (rfl : range (j₁ : N₁ → Pt) = range (j₁ : N₁ → Pt)) C J
        norm_mvfderiv_cobordismFixedBoundary_sphereProductInclusion hδ hFred hOnto
        (hδη.trans_le hηr) hr.le hBd (hEndJ d z) hMat
    exact ⟨r₀, ε, εw, Bad, hr₀, hε, hεw, hClosed, hThin,
      fun y hp hBad hVal hb hLp ↦ hApply y.strip hp hBad (hEndJ d y) hVal hb hLp⟩
  obtain ⟨Good, hDense, hGδ, hReg⟩ :=
    exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers
      (fun d (z : X d) ↦ z.param) (fun d (z : X d) ↦ z.strip.map) Reg
      ι (cobordismFixedBoundary_sphereProductInclusion D).contMDiff hδ.le (hδη.trans_le hηr) ends
      (fun d z ↦ z.strip.smooth) hEndJ hLocal
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with p hp
  intro x y v hv
  obtain ⟨c, hc⟩ := hCover p x
  obtain ⟨c', hc'⟩ := hCover p y
  exact hReg (c, c') (⟨p, x, y, v, hc.symm, hc'.symm, hv⟩ : X (c, c')) hp

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual
