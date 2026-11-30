module

public import JainFirst.Native.BlockGPointwise

/-!
# SLG verification and open gluing premises

This is partial progress on contracts U1/U2/U4/U5. No gluing acceptance statement
has been proved without analytic premises, and no card or frozen interface is changed.

## Unconditional content

`BlockGDiscCoordinates` identifies the nested SLICE2 triangle coordinates with the
actual function-valued strip target. The regrouping is a smooth diffeomorphism,
intertwines the two specified product structures, and induces an integral class
equivalence. Marked-disc reparametrizations and boundary evaluation are transported
on the actual quotient, without using a chosen counted subset.

`constantStripBubbleFiberEquiv` identifies the literal frozen-interface carrier with
`Slice.Block.CornerBubbleFiber`. Its cardinality is nine, with six lower and three
upper discs. The stationary main strip is retained and removed only through the
existing proved `Gluing.constantStripDiscFiberEquiv`. These are nodal configurations;
no statement identifies them with actual ends of a smoothed moduli space.

## Conditional acceptance statements and every open hypothesis

`twoLevel_endGluingAcceptance_of_pointwise` concludes the literal
`NativeInterface.EndGluingAcceptance` on native block strip moduli, the existing
geometric breaking relation lifted to the translation quotient, and the actual
integral labelled class group. `constantStripBubbleGluingAcceptance_of_pointwise`
concludes the literal `NativeInterface.ConstantStripBubbleGluingAcceptance` for
`stripData`, its zero Hamiltonian, the common product structure, and the nine-element
bubble carrier. The latter uses the explicitly defined main-plus-labelled-disc class.

Neither theorem constructs the following inputs. The second requires them for every
actual nodal configuration. These are all its non-typeclass hypotheses:

* `hclassOf`: the specified quotient class map agrees with the native polygon class
  of every nonstationary representative. A map on an arbitrary Maslov quotient is
  insufficient. Existence of this class map is not proved here.
* `hH`, `hC`, `hr`, `hsmall`: nonnegative inverse bound, remainder bound and radius,
  with `4 * H * C * r <= 1`.
* `hDQ`, `hQ`: actual exact right inverses and their uniform bound on the whole neck
  tail. Native Banach spaces and equation/derivative realization must come from the
  SLF work. No arbitrary Banach operator is claimed to be that native derivative.
* `hquad`, `hdefect`: the displayed uniform quadratic remainder estimate and
  `H * norm (f R 0) <= r / 2`. Pregluing and inverse comparison estimates must
  establish these in the frozen norms; their native block realization is open.
* `hf`, `hDc`, `hQc`: continuity of the nonlinear equation at each fixed ball point,
  and continuity of the derivative and inverse on each fixed vector. Operator-norm
  continuity is not required. These pointwise geometric hypotheses remain open.
* `hrepr`, `hread`: continuity of representation and recovered neck coordinate on
  the prescribed domains, in the actual geometric topology.
* `hinto`: every small slice zero represents a native strip in the prescribed set.
* `hgauge`: reading any represented small slice zero recovers exactly its neck.
* `hrecover`: every strip of the independently prescribed set has a small slice-zero
  representative at its read neck. This is coverage of every nearby strip, not
  merely of the constructed image.
* `hclass`: represented zeros have actual nonstationary native representatives
  whose integral class is exactly the broken class or the main-plus-disc class.
* `hopen`, `htrace`: the set is open and contains eventually every sequence with
  the prescribed geometric limit.
* `hneck`: for every sequence inside that set, geometric convergence to the given
  building is equivalent to divergence of its recovered neck.

The Banach spaces, families `f,D,Q`, constants, independently prescribed neighbourhood,
representation/read maps, quotient class map, and, for bubbles, fixed geometric
convergence relation are explicit data parameters. Their existence and geometric
realization are not hidden in a structure. The topology instance on native strip
moduli is an input. `GromovTopologyAcceptance` is not proved here; SLC must identify
the topology with its full geometric convergence relation. No SLF or SLC statement
has been re-proved or assumed under another theorem name.

The private proof constructs the corrections using
`StripGluing.exists_unique_zero_in_slice`, obtains their continuity from
`Floer.V5.NativeGluing.norm_sub_le_twice_picard_error` under uniform bounds and
pointwise continuity, and reuses `Gluing.sliceZeroHomeomorph` and
`Gluing.recoveredModuliHomeomorph`. The actual collar parameter is `exp (-R)`.
Uniqueness, surjectivity, integral class and the two-sided convergence assertion
are all retained in the frozen acceptance conclusion.

## Source contracts and adaptation status

Sources were read from local PDFs using Python plus pypdf. The two arXiv sources
were also fetched directly with the web tool. Receipt and extracted pages:
`.lake/scratch_SLG/source_manifest.json`, `Oh2.txt`, `Sch.txt`, `BC07.txt`, `FOOO.txt`.

* U1: Oh II, PDF 157, 160--162; Schmaeschke arXiv:1606.05327v1, Theorem 7.1,
  PDF 71. Regular components, matched transverse ends, small weights and uniform
  estimates are source inputs. Boundary-preserving native splicing and uniform
  comparisons in the frozen norms are still required for this block.
* U2: Oh II, Propositions 15.5.9--15.5.10, PDF 163--164; Schmaeschke, Lemma 7.13,
  PDF 87--90. Energy-conserving Gromov convergence must yield small weighted
  coordinates and a separated translation gauge. Remark 7.12, PDF 87, rules out
  simply asserting operator-norm continuity for the translated inverse. The new
  pointwise argument addresses that abstract continuity step only.
* U4/U5: Oh II, Theorem 16.4.4, PDF 195--197; Biran--Cornea arXiv:0708.4221v1,
  Assumption 4.1.1 / Theorem 4.1.2, PDF 26--27, and uniqueness in section 4.8,
  PDF 54--58. Equation/evaluation regularity, native stabilization of the constant
  strip, and recovery are required. Biran--Cornea's same-Lagrangian two-disc
  setting is not itself a proved constant-strip/two-label adaptation. FOOO II,
  PDF 422--426, uses a different neck norm and refers elsewhere for surjectivity
  on PDF 426. No source is treated as a native Lean proof.

No contradiction in the frozen interface is established. The norm-continuity issue
concerns one reuse theorem's hypotheses. For H = 0, the existing SLICE2 stationary
classification already identifies the main strip; nonzero-H flow transport is outside
this block. No additional U5 nonzero-H claim is made.

The other lanes' current ledgers were inspected, without importing or changing their
new files. `BlockFAudit` does not supply a native Fredholm/regularity acceptance;
`BlockCAudit` does not supply stable extraction or a Gromov topology. Thus they cannot
currently discharge the explicit analytic or topology hypotheses above. The SLC
scope observation is also visible directly in the frozen interface:
`CompactificationAcceptance` quantifies over every positive arity. A unary block
collar does not prove that global proposition or its higher-arity instances. The
assembler still needs a unary specialization/consumer or the additional arity proofs.

## Remaining obstructions and estimates

These are uncalibrated new-line estimates after reuse and overlap with SLF/SLC.
They are not a measured reduction in the root budget.

* U1 native weighted splice, derivative comparison, uniform inverse, nonlinear
  equation realization and pointwise parameter continuity: 2000--5000 lines.
* U2 weighted recovery, gauge uniqueness, geometric topology and neighbourhood
  coverage: 2000--5000 lines, overlapping U1 and SLC.
* U4 constant ghost stabilization, actual single-evaluation operator realization,
  disc-node inverse/quadratic estimates and multiplicity-one recovery:
  2500--5500 lines, overlapping SLF and SLC.

The unreduced ranges sum to 6500--15500 lines; overlaps must be removed before
using that sum as a total. No unconditional strip gluing,
disc smoothing, exhaustive compactified boundary, finite actual strip count or
`mu1_sq_eq` has been obtained. The latter two are assembler consumers after these
acceptance premises are discharged.

The commands below print every public signature and its actual axiom dependencies.
-/

public noncomputable section

#check @JainFirst.Native.BlockG.triangleCoordinates
#print axioms JainFirst.Native.BlockG.triangleCoordinates

#check @JainFirst.Native.BlockG.pullback_triangleProductStructure
#print axioms JainFirst.Native.BlockG.pullback_triangleProductStructure

#check @JainFirst.Native.BlockG.triangleClassEquiv
#print axioms JainFirst.Native.BlockG.triangleClassEquiv

#check @JainFirst.Native.BlockG.upperMaslov
#print axioms JainFirst.Native.BlockG.upperMaslov

#check @JainFirst.Native.BlockG.upperFiberEquiv
#print axioms JainFirst.Native.BlockG.upperFiberEquiv

#check @JainFirst.Native.BlockG.card_upperFiber
#print axioms JainFirst.Native.BlockG.card_upperFiber

#check @JainFirst.Native.BlockG.lowerMaslov
#print axioms JainFirst.Native.BlockG.lowerMaslov

#check @JainFirst.Native.BlockG.lowerFiberEquiv
#print axioms JainFirst.Native.BlockG.lowerFiberEquiv

#check @JainFirst.Native.BlockG.card_lowerFiber
#print axioms JainFirst.Native.BlockG.card_lowerFiber

#check @JainFirst.Native.BlockG.constantStripBubbleFiberEquiv
#print axioms JainFirst.Native.BlockG.constantStripBubbleFiberEquiv

#check @JainFirst.Native.BlockG.card_constantStripBubble
#print axioms JainFirst.Native.BlockG.card_constantStripBubble

#check @JainFirst.Native.BlockG.finite_constantStripBubble
#print axioms JainFirst.Native.BlockG.finite_constantStripBubble

#check @JainFirst.Native.BlockG.StripRelativeClass
#print axioms JainFirst.Native.BlockG.StripRelativeClass

#check @JainFirst.Native.BlockG.constantStripBubbleClass
#print axioms JainFirst.Native.BlockG.constantStripBubbleClass

#check @JainFirst.Native.BlockG.stripModuliPoint
#print axioms JainFirst.Native.BlockG.stripModuliPoint

#check @JainFirst.Native.BlockG.TwoLevelConvergence
#print axioms JainFirst.Native.BlockG.TwoLevelConvergence

#check @JainFirst.Native.BlockG.twoLevel_endGluingAcceptance_of_pointwise
#print axioms JainFirst.Native.BlockG.twoLevel_endGluingAcceptance_of_pointwise

#check @JainFirst.Native.BlockG.constantStripBubbleGluingAcceptance_of_pointwise
#print axioms JainFirst.Native.BlockG.constantStripBubbleGluingAcceptance_of_pointwise
