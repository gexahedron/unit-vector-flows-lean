module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback
public import JainFirst.Pairwise.CylindricalGraphFredholmEnds

/-!
# Package MC, cylinder side (agent `dmc`)

For any admissible family `F` over the generic edge-first constructor
`NativeCylindricalEdgeFirst.data RD h₀ Q (R · Im rot)` (any compact ends `Q`, any lower structure; the seed
`actualSharedData` and every `endsSharedData a (ends p) s` are instances), every diagonal strip `u` of a member
`F.data b` (outgoing profile at every stage, incoming profile at the proper stages):

* lies over one literal crossing `c_k = nativeCylindricalSelectedEndPoint W k` (constant projection,
  `NativeCylindricalDiagonal.{outgoing,incoming_same_end}_constant_projection`, with the zero Hamiltonian and the
  exterior projection condition derived from `Family.sameHamiltonian`, `Family.exterior_readback` and
  `NativeCylindricalEdgeFirst.data_projection_J`), whose planar slope is one of the three crossing slopes;
* near the fibre over `c_k` the member is `i ⊕ J_{Q k}` (`Family.exterior_readback` and
  `NativeCylindricalEdgeFirst.data_at_end`): `ProductNearFibre`;
* the upper brane lies over the crossing (`horizontalEndEmbedding_mem_upper`, `selected_fibre_eq_compactEnd_range`):
  `UpperOverCrossing`;
* `u` is the literal fibre insertion of a nonstationary compact strip `v` of `Q k`
  (`NativeCylindricalDiagonal.Fibre.projectStrip`, `insertMap_projectMap`), with chords on the compact lower set and
  on the range of the compact end embedding.

No regularity, no carrier homeomorphism used as a substitute for an analytic statement.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## Boundary-set monotonicity and chord congruence of strips (same map) -/

section Mono

variable {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ' : SmoothTwoForm I' M'} {D' : StripData σ'}

/-- The same chord path, read with larger boundary sets. -/
def chordMono {L₀ L₁ K₀ K₁ : Set M'} (h₀ : L₀ ⊆ K₀) (h₁ : L₁ ⊆ K₁)
    (x : HamiltonianChord D' L₀ L₁) : HamiltonianChord D' K₀ K₁ :=
  ⟨x.val, h₀ x.property.1, h₁ x.property.2.1, x.property.2.2⟩

@[simp] theorem chordMono_val {L₀ L₁ K₀ K₁ : Set M'} (h₀ : L₀ ⊆ K₀) (h₁ : L₁ ⊆ K₁)
    (x : HamiltonianChord D' L₀ L₁) : (chordMono h₀ h₁ x).val = x.val := rfl

/-- The same strip map, read with larger boundary sets. -/
def stripMono {L₀ L₁ K₀ K₁ : Set M'} (h₀ : L₀ ⊆ K₀) (h₁ : L₁ ⊆ K₁)
    {x y : HamiltonianChord D' L₀ L₁} (u : Strip D' x y) :
    Strip D' (chordMono h₀ h₁ x) (chordMono h₀ h₁ y) where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower s := h₀ (u.atLower s)
  atUpper s := h₁ (u.atUpper s)
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

@[simp] theorem stripMono_map {L₀ L₁ K₀ K₁ : Set M'} (h₀ : L₀ ⊆ K₀) (h₁ : L₁ ⊆ K₁)
    {x y : HamiltonianChord D' L₀ L₁} (u : Strip D' x y) : (stripMono h₀ h₁ u).map = u.map := rfl

/-- The same strip map between equal chords. -/
def stripCongr {L₀ L₁ : Set M'} {x y x' y' : HamiltonianChord D' L₀ L₁}
    (hx : x = x') (hy : y = y') (u : Strip D' x y) : Strip D' x' y' where
  map := u.map
  atOutput t := by rw [← hy]; exact u.atOutput t
  atInput t := by rw [← hx]; exact u.atInput t
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

@[simp] theorem stripCongr_map {L₀ L₁ : Set M'} {x y x' y' : HamiltonianChord D' L₀ L₁}
    (hx : x = x') (hy : y = y') (u : Strip D' x y) : (stripCongr hx hy u).map = u.map := rfl

end Mono

/-! ## The cylinder side -/

local instance correspondenceVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance correspondenceSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance correspondenceRestManifold {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

section Generic

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}

local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))

/-- A strip in one constant planar fibre is the literal insertion of a strip of the compact end equation, between
the projected chords (`Fibre.projectStrip`; the chords are the projections of the actual end chords). -/
theorem exists_compactStrip_of_constant {σ : ℝ → ℝ} {x₀ : ℝ} (P' : Set Cpt) (rest : Set (D → UnitSphere))
    (A : StripData (form D)) (B : StripData (NativeCylindricalEdgeFirst.compactForm D))
    (hA : ∀ t p, A.hamiltonian (t, p) = 0) (hB : ∀ t p, B.hamiltonian (t, p) = 0)
    (hJ : ∀ (t : ℝ) (p : Cpt) (v : TangentSpace IK p),
      A.complexStructure.tangentEndomorphism
          (t, NativeCylindricalDiagonal.Fibre.compactInsertion (cobordismFixedPlanarParam σ x₀) p)
          ((0, v.1), v.2) =
        ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
          (B.complexStructure.tangentEndomorphism (t, p) v).2))
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) (hc : ∀ q, (u.map q).1.1 = cobordismFixedPlanarParam σ x₀) :
    ∃ (a b : HamiltonianChord B P'
        (NativeCylindricalDiagonal.Fibre.compactUpper hR rest (cobordismFixedPlanarParam σ x₀)))
      (v : Strip B a b),
      u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ x₀) v.map := by
  have hin : (input.val chordStart).1.1 = cobordismFixedPlanarParam σ x₀ := by
    rw [← u.atInput chordStart]
    exact hc _
  have hout : (output.val chordStart).1.1 = cobordismFixedPlanarParam σ x₀ := by
    rw [← u.atOutput chordStart]
    exact hc _
  obtain ⟨a, rfl⟩ : ∃ a, NativeCylindricalDiagonal.Fibre.insertChord hR σ x₀ P' rest A B hA hB a = input :=
    ⟨_, NativeCylindricalDiagonal.Fibre.insertChord_projectChord hR σ x₀ P' rest A B hA hB input hin⟩
  obtain ⟨b, rfl⟩ : ∃ b, NativeCylindricalDiagonal.Fibre.insertChord hR σ x₀ P' rest A B hA hB b = output :=
    ⟨_, NativeCylindricalDiagonal.Fibre.insertChord_projectChord hR σ x₀ P' rest A B hA hB output hout⟩
  exact ⟨a, b, NativeCylindricalDiagonal.Fibre.projectStrip hR σ x₀ P' rest A B hA hB hJ u hc,
    (NativeCylindricalDiagonal.Fibre.insertMap_projectMap _ u.map hc).symm⟩

/-- Nonstationarity passes from the inserted strip to the compact strip. -/
theorem nonstationary_of_insertMap {c : ℂ} {A : StripData (form D)}
    {B : StripData (NativeCylindricalEdgeFirst.compactForm D)} {L₀ L₁ : Set (Target D)}
    {K₀ K₁ : Set Cpt} {input output : HamiltonianChord A L₀ L₁} {a b : HamiltonianChord B K₀ K₁}
    (u : Strip A input output) (v : Strip B a b)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap c v.map) (hu : u.Nonstationary) :
    v.Nonstationary := by
  obtain ⟨s, s', t, h⟩ := hu
  refine ⟨s, s', t, fun he ↦ h ?_⟩
  rw [huv]
  exact congrArg (NativeCylindricalDiagonal.Fibre.compactInsertion c) he

end Generic

section Family

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "Cpt" => ((UnitSphere × UnitSphere) × (RD → UnitSphere))
local notation "IK" =>
  (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel RD))
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance correspondenceTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance correspondenceTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The upper brane over each crossing.** The upper brane of the stage contains the horizontal end cylinder through
the selected crossing over the compact end brane, and its fibre over the crossing is exactly that brane (for the torus
crossing at the proper stages). -/
theorem upperOverCrossing (s : Finset E) (k : Fin 3) (he : k = 1 → edge ∉ s) :
    UpperOverCrossing RD (upperEmbedding edge hR s)
      (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))
      (nativeCylindricalSelectedEndPoint W k) := by
  refine ⟨⟨1, one_pos, fun x hx n ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hdom : (x, n) ∈ endCylinderDomain edge hR W s k := by
      obtain ⟨h₁, h₂⟩ := hx
      fin_cases k
      · change W.C < x
        change W.outgoingCrossing - 1 < x at h₁
        linarith [W.outgoingCrossing_mem.1]
      · change x < -W.C
        change x < W.torusCrossing + 1 at h₂
        linarith [W.torusCrossing_mem.2]
      · change x < -W.C
        change x < W.antidiagonalCrossing + 1 at h₂
        linarith [W.antidiagonalCrossing_mem.2]
    have h := horizontalEndEmbedding_mem_upper edge hR W s k he ⟨(x, n), hdom⟩
    rw [horizontalEndEmbedding_apply] at h
    exact h
  · rw [← selected_fibre_eq_compactEnd_range edge hR W s k he]
    rw [upperEmbedding_range] at hy
    exact hy


/-- Every member has the zero Hamiltonian of the constructor. -/
theorem family_hamiltonian_zero {J₀ : SmoothAlmostComplexStructure IK Cpt}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm RD).Compatible J₀)
    (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm RD))
    (F : Family RD W (NativeCylindricalEdgeFirst.data RD h₀ Q (R * horizontalTraceRotation.im)))
    (b : HilbertParameters) (t : ℝ) (x : Target RD) :
    (F.data b).hamiltonian (t, x) = 0 := by
  rw [F.sameHamiltonian b]
  rfl

/-- The exterior projection condition of every member (frozen exterior, standard planar block of the constructor). -/
theorem family_exterior_J {J₀ : SmoothAlmostComplexStructure IK Cpt}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm RD).Compatible J₀)
    (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm RD))
    (F : Family RD W (NativeCylindricalEdgeFirst.data RD h₀ Q (R * horizontalTraceRotation.im)))
    (b : HilbertParameters) (t : ℝ) (x : Target RD)
    (hx : cobordismFixedBoundary_planarProjection (N := RD → UnitSphere) (I := sphereProductModel RD) x ∈
      NativeCylindricalDiagonal.exteriorRegion W)
    (v : TangentSpace (Model RD) x) :
    mvfderiv (Model RD) (cobordismFixedBoundary_planarProjection (N := RD → UnitSphere)
        (I := sphereProductModel RD)) x
        ((F.data b).complexStructure.tangentEndomorphism (t, x) v) =
      Complex.I * mvfderiv (Model RD) (cobordismFixedBoundary_planarProjection (N := RD → UnitSphere)
        (I := sphereProductModel RD)) x v := by
  rw [F.exterior_readback b t x hx]
  exact NativeCylindricalEdgeFirst.data_projection_J RD h₀ Q _ t x v

/-- **Product structure near each end fibre** for every member: on the open neighbourhood
`selectedEndNeighborhood W k` of the crossing the member is `i ⊕ J_{Q k}`. -/
theorem family_productNearFibre {J₀ : SmoothAlmostComplexStructure IK Cpt}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm RD).Compatible J₀)
    (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm RD))
    (F : Family RD W (NativeCylindricalEdgeFirst.data RD h₀ Q (R * horizontalTraceRotation.im)))
    (b : HilbertParameters) (k : Fin 3) :
    ProductNearFibre RD (F.data b) (Q k) (selectedEndNeighborhood W k) := by
  intro t z hz x v
  rw [F.exterior_readback b t ((z, x.1), x.2) hz.1]
  exact NativeCylindricalEdgeFirst.data_at_end RD h₀ Q (nativeCylindricalEndScale_pos hR) k t hz.2 x v

/-- The vertical equation over the selected crossing. -/
theorem family_vertical_J {J₀ : SmoothAlmostComplexStructure IK Cpt}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm RD).Compatible J₀)
    (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm RD))
    (F : Family RD W (NativeCylindricalEdgeFirst.data RD h₀ Q (R * horizontalTraceRotation.im)))
    (b : HilbertParameters) (k : Fin 3) (t : ℝ) (p : Cpt) (v : TangentSpace IK p) :
    (F.data b).complexStructure.tangentEndomorphism
        (t, NativeCylindricalDiagonal.Fibre.compactInsertion (nativeCylindricalSelectedEndPoint W k) p)
        ((0, v.1), v.2) =
      ((0, ((Q k).complexStructure.tangentEndomorphism (t, p) v).1),
        ((Q k).complexStructure.tangentEndomorphism (t, p) v).2) := by
  have h := family_productNearFibre edge hR W h₀ Q F b k t _ (selectedEndPoint_mem_neighborhood W k) p
    ((0, v.1), v.2)
  change (F.data b).complexStructure.tangentEndomorphism
      (t, ((nativeCylindricalSelectedEndPoint W k, p.1), p.2)) ((0, v.1), v.2) = _
  simpa only [mul_zero, Prod.eta] using h

/-- **The cylinder side of package MC** for one diagonal strip of one member. -/
theorem exists_fibre_correspondence {J₀ : SmoothAlmostComplexStructure IK Cpt}
    (h₀ : (NativeCylindricalEdgeFirst.compactForm RD).Compatible J₀)
    (Q : Fin 3 → StripData (NativeCylindricalEdgeFirst.compactForm RD))
    (F : Family RD W (NativeCylindricalEdgeFirst.data RD h₀ Q (R * horizontalTraceRotation.im)))
    (hQ : ∀ (k : Fin 3) (t : ℝ) (p : Cpt), (Q k).hamiltonian (t, p) = 0)
    (s : Finset E) (b : HilbertParameters) {profile : ℝ → ℝ}
    (hprof : profile = W.outgoingProfile ∨ (profile = W.incomingProfile ∧ edge ∉ s))
    (P' : Set Cpt)
    {input output : HamiltonianChord (F.data b) (cobordismFixedBoundaryLower profile P')
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip (F.data b) input output) (hu : StripClass.diagonal.mem u) :
    ∃ (k : Fin 3) (y₀ m : ℝ) (_ : HasDerivAt profile m y₀) (_ : m < 0)
      (_ : m = deriv W.outgoingProfile W.outgoingCrossing ∨
        m = deriv W.incomingProfile W.torusCrossing ∨
        m = deriv W.incomingProfile W.antidiagonalCrossing)
      (Z : Set ℂ) (_ : IsOpen Z) (_ : cobordismFixedPlanarParam profile y₀ ∈ Z)
      (_ : ProductNearFibre RD (F.data b) (Q k) Z)
      (_ : UpperOverCrossing RD (upperEmbedding edge hR s)
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))
        (cobordismFixedPlanarParam profile y₀))
      (x y : HamiltonianChord (Q k) P'
        (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))))
      (v : Strip (Q k) x y),
      u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam profile y₀) v.map ∧
        v.Nonstationary := by
  obtain ⟨hsame, hns⟩ := hu
  have hA := family_hamiltonian_zero edge hR W h₀ Q F b
  have hπ := family_exterior_J edge hR W h₀ Q F b
  -- the common packaging, once the crossing `k` and the constant projection are known
  have hpack : ∀ (k : Fin 3) (y₀ : ℝ), cobordismFixedPlanarParam profile y₀ =
      nativeCylindricalSelectedEndPoint W k → (k = 1 → edge ∉ s) →
      (∀ q, (u.map q).1.1 = cobordismFixedPlanarParam profile y₀) →
      ∃ (Z : Set ℂ) (_ : IsOpen Z) (_ : cobordismFixedPlanarParam profile y₀ ∈ Z)
        (_ : ProductNearFibre RD (F.data b) (Q k) Z)
        (_ : UpperOverCrossing RD (upperEmbedding edge hR s)
          (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))
          (cobordismFixedPlanarParam profile y₀))
        (x y : HamiltonianChord (Q k) P'
          (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))))
        (v : Strip (Q k) x y),
        u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam profile y₀) v.map ∧
          v.Nonstationary := by
    intro k y₀ hpt he hc
    have hJ : ∀ (t : ℝ) (p : Cpt) (v : TangentSpace IK p),
        (F.data b).complexStructure.tangentEndomorphism
            (t, NativeCylindricalDiagonal.Fibre.compactInsertion (cobordismFixedPlanarParam profile y₀) p)
            ((0, v.1), v.2) =
          ((0, ((Q k).complexStructure.tangentEndomorphism (t, p) v).1),
            ((Q k).complexStructure.tangentEndomorphism (t, p) v).2) := by
      intro t p v
      rw [hpt]
      exact family_vertical_J edge hR W h₀ Q F b k t p v
    obtain ⟨a, a', v, huv⟩ := exists_compactStrip_of_constant P' (remainingStage edge s) (F.data b) (Q k)
      hA (hQ k) hJ u hc
    have hU : NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (cobordismFixedPlanarParam profile y₀) ⊆
        range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k)) := by
      rw [hpt, selected_fibre_eq_compactEnd_range edge hR W s k he]
    refine ⟨selectedEndNeighborhood W k, selectedEndNeighborhood_isOpen W k, ?_,
      family_productNearFibre edge hR W h₀ Q F b k, ?_, chordMono subset_rfl hU a,
      chordMono subset_rfl hU a', stripMono subset_rfl hU v, huv, ?_⟩
    · rw [hpt]
      exact selectedEndPoint_mem_neighborhood W k
    · rw [hpt]
      exact upperOverCrossing edge hR W s k he
    · exact nonstationary_of_insertMap u (stripMono subset_rfl hU v) huv hns
  rcases hprof with rfl | ⟨rfl, hs⟩
  · -- outgoing profile: every strip lies over the outgoing crossing
    have hc : ∀ q, (u.map q).1.1 = cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing :=
      fun q ↦ (NativeCylindricalDiagonal.outgoing_constant_projection W P' (remainingStage edge s)
        (F.data b) hA hπ u q).trans
        (NativeCylindricalDiagonal.Fibre.outgoing_chord_point W P' (remainingStage edge s) (F.data b) hA
          output)
    obtain ⟨Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩ :=
      hpack 0 W.outgoingCrossing rfl (fun h ↦ absurd h (by decide)) hc
    exact ⟨0, W.outgoingCrossing, _,
      ((NativeCylindricalDiagonal.outgoingProfile_differentiable W) _).hasDerivAt,
      W.crossing_derivatives_neg.1, Or.inl rfl, Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩
  · -- incoming profile at a proper stage: equal ends lie over the torus or the antidiagonal crossing
    have hconst := NativeCylindricalDiagonal.incoming_same_end_constant_projection W P'
      (remainingStage edge s) (F.data b) hA hπ u (congrArg Complex.re hsame)
    obtain ⟨r, hr⟩ := output.property.1.1
    have hre : (output.val chordStart).1.1.re = r := by rw [← hr, cobordismFixedPlanarParam_re]
    rcases NativeCylindricalDiagonal.incoming_chord_crossing W P' (remainingStage edge s) (F.data b) hA
      output with ht | ha
    · have hpoint : (output.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.torusCrossing := by
        rw [← hr, hre.symm.trans ht]
      obtain ⟨Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩ :=
        hpack 1 W.torusCrossing rfl (fun _ ↦ hs) (fun q ↦ (hconst q).trans hpoint)
      exact ⟨1, W.torusCrossing, _,
        ((NativeCylindricalDiagonal.incomingProfile_differentiable W) _).hasDerivAt,
        W.crossing_derivatives_neg.2.1, Or.inr (Or.inl rfl), Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩
    · have hpoint : (output.val chordStart).1.1 =
          cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing := by
        rw [← hr, hre.symm.trans ha]
      obtain ⟨Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩ :=
        hpack 2 W.antidiagonalCrossing rfl (fun h ↦ absurd h (by decide))
          (fun q ↦ (hconst q).trans hpoint)
      exact ⟨2, W.antidiagonalCrossing, _,
        ((NativeCylindricalDiagonal.incomingProfile_differentiable W) _).hasDerivAt,
        W.crossing_derivatives_neg.2.2, Or.inr (Or.inr rfl), Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩

end Family

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence
