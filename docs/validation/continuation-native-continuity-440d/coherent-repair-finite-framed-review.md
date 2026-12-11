# Independent source review: Finite and Framed elaboration repairs

Result: source-only PASS for the two exact candidates below. No Lean compilation, local cold build, or branch mutation was performed.

## Immutable sources

Peer baseline: fad1dfdc9ab55bcd47ef39905b62b969df99fc2f, JainFirst/Unconditional/ContinuationCoherentCorrections/.

Finite.lean:
- Baseline Git blob c4450b8d7ca716af9ab0fb55f716e75b7e127373, 9707 UTF-8 bytes.
- Candidate Git blob d5ff5df3722545d3060c189d78cbbf9d38b7a4e5, 9747 UTF-8 bytes.
- Independently recomputed candidate SHA-256: 547e29a5acd3bf08a816d61d8fae8f59356707b2a4478e72709238a0766029b7.

Framed.lean:
- Baseline Git blob 70911ec318f66e93fb253d45d21a9e6b8f279a08, 6777 UTF-8 bytes.
- Candidate Git blob 01cf8e4546471777d0b74395fd38296f738c4e85, 6852 UTF-8 bytes.
- Independently recomputed candidate SHA-256: d8710cec2e72b623b5204771d6431bddc3d5095a7c0b2c5b23ee925bf89a199f.

The baseline identities were independently confirmed at the pinned peer commit. Full executable string comparisons verified the complete candidate contents from the exact transformations described below, with no other byte change.

## Finite: precise change and contract effect

Exactly one scoped command is inserted before the documentation comment of later_correction:

omit [forall p, CompleteSpace (E p)] in

The actual Lean candidate uses the original Unicode forall symbol. Scope is the following theorem only. The theorem's equality, its arguments S/hN/p/hp, both correction expressions, and its rfl proof are unchanged. The correction-family structure and the later definition remain byte-identical.

This intentionally removes an unnecessary automatically included completeness premise from a reflexive restriction lemma. It is a stronger lemma applicable without that unused class assumption; it is not accurate to describe the complete public telescope as literally unchanged. No premise is added, no correction state is reselected, and the same later-family equality is proved by the same rfl.

Within nonempty_finiteSliceCorrections only the binder names hB, hC and hA become _hB, _hC and _hA. Each old name occurs exactly once in the baseline, at its declaration. All three assumptions retain their positions and identical types. Completeness for the actual Newton construction remains available. The construction proof, all common constants, threshold, radius, correction family, estimates, slice clause, and uniqueness conclusion are byte-identical.

## Framed: Newton signature and exact instantiation

The unchanged Newton source at the peer pin has Git blob b651b603583193d3f4ecbdfec16b65a4758bd783.

exists_uniform_exponential_slice_zeros has implicit P and dependent E/F families; explicit arguments length, f, D, Q, region; implicit real constants rho/B/C/kappa/A/start; and residual hypothesis:
forall p, start <= length p -> norm (f p 0) <= A * exp (-(kappa * length p)).
Its output includes N with start <= N and one family x at every parameter above N.

The candidate makes the previously intended instantiation explicit:
- P := Ici A.neck.
- E := Src.
- F := fun _ => StripLp (E := X) 4.
- start := max A.neck N0.
- length := fun R : Ici A.neck => R.val.

The actual candidate retains the original Unicode identifiers. The typed projection is the same subtype value map as the original Subtype.val. The pre-existing hres already has premise max A.neck N0 <= R.val, so specifying start does not invent a new threshold restriction. It resolves the intended argument from that exact hypothesis.

The returned hN is consequently max A.neck N0 <= N. The unchanged final transitivity term still derives A.neck <= N using le_max_left. The supplied f, D, A.inverse, region, B.radius_pos, A.bound_pos, B.constant_nonneg, hKappa, hC0, hregion, A.right_inverse, A.norm_le, hquad and hres remain identical.

Exactly one local letI spelling becomes let. Its complete dependent CompleteSpace type and witness body are unchanged, following the reported compiler style hint. No completeness hypothesis is added to the public theorem. All public statements and the proof outside that spelling and Newton-call annotations are byte-identical.

No frame, inverse, phase, radius, correction witness, region, rate or neck function is reselected; the existing Newton existential supplies the same kind of family on the same parameter set.

## Named-argument compatibility review

Renaming hB/hC/hA changes those named-argument labels. A caller explicitly using the old labels would need to follow the renaming, although positional calls and the mathematical proposition are unchanged.

The reviewer fetched and searched all 21 Lean files in the pinned peer namespace (19 implementations and two audits). The sole actual call of nonempty_finiteSliceCorrections is in FramedFinite.lean, blob 908253a500534b5ca58cd2fd2b196c5b8e2df9d9. It supplies all three arguments positionally. Classes.lean calls exists_framed_slice_zeros positionally. Audit/GenericAudit references are quoted declaration names only. No later_correction application was found outside its definition and the audit name inventories.

The active owned CoherentAdapter, blob 81d5e0ca6b2055a73f41a5940fbb37e05960a7c1 at validation head 78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356, contains no call of these three declarations or old named labels.

This is a bounded caller review of the actual relevant source, not a claim about arbitrary external future callers.

## Decision and remaining gate

APPROVE both exact candidates for validation. They repair the reported unused-section/binder and underconstrained Newton-instantiation issues without weakening the construction theorem or changing the mathematical task.

No imports, compiler options, linter settings, resource budgets, proof shortcuts or audit inventories are changed. The one intentional public-type strengthening and named-argument label changes are recorded above. Successful strict compilation and actual public-type/axiom evidence remain pending; this static review does not establish them.
