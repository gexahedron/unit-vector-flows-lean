# Independent review of imported projection views

Accepted the narrow amendment to the outside-repository evidence review helper. Its SHA256 is `956bbcc5466972cf7f6f750b6aebc06dddc8b28a63196bdac6cdb89e8324f9f2`. No Lean source, standard checker, or compiled artifact was changed or executed by this review.

The fourth hosted audit emits exactly twelve dependency fields: eleven proof projections as `axiomInfo` and the map projection as a definition. All twelve names, owners, complete rendered types and fingerprints were independently read from the immutable audit log and matched to the recorded field inventory. The two defining structure sources were read at proof commit `e5c73b8dd1ce617983554552d2610fa97e990345` and matched to their exact SHA256 bindings.

The installed Lean 4.36 primary sources justify this classification. `Meta/Structure.lean` builds Prop-valued projections as theorem declarations and data projections as definitions. `AddDecl.lean` exposes a theorem's normal module signature as `axiomInfo`, while its checked theorem body is retained internally. `CollectAxioms.lean` computes exported dependency information from the private view and consults that information before interpreting an imported visible declaration. An imported signature therefore does not introduce a new assumed theorem.

The amendment hardcodes the exact twelve expected names and their specific kinds, retains owner checks, and adds immutable defining-source hashes. It does not generally allow imported axioms, weaken any owned declaration gate, change recursive axiom allowances, or modify source/import/output/freshness checks. An exact reversal of those changes reproduces the frozen original helper byte for byte.

Independent inspection of the same audit stream finds 217 owned declarations, comprising 79 theorems and 138 definitions. Their recorded recursive axiom union is exactly `Classical.choice`, `Quot.sound`, and `propext`. Every owned `axiom` kind remains prohibited by the helper. Full corrected artifact validation and original-action mathematical acceptance remain separate reviews.

The initial rejected evidence report remains present. This review performs no checker execution, Lean run, publication or upload.

Machine-readable review SHA256: `60537184dbda9576c2df45fe31df256371dcfa060bdc83877f1fcebbcbaa01b9`.
