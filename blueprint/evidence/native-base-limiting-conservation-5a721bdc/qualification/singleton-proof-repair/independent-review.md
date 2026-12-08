# PR12 singleton retained-index repair

PASS for exact source and mathematical scope; compiler acceptance remains pending.

The authenticated failed source `7567490c711b969d3281eef80daed6fd29486815b464d83f7c942b11cb65aeb5` changes to `7d9b3a0d42fc75ee0643dd63f3a099ac567556bf080d813149c06c16d67ffd45` by exactly one proof-body replacement: expose the already specialized `Fin (0+1)` constant sums as `Fin 1`, rewrite the real and integer singleton sums separately, then cancel `u.energy-u.energy`. All bytes outside that replacement are identical.

The universal `LocalRelativeChainEnergyIndexAt` law was already applied with N=0 to the same strip u, original transport T/index m, and comparison transport U/index n at the same retained weight. Its full original chord conditions are discharged by the same rfl/empty-carrier witnesses. The new `change` introduces no assumption or witness. Singleton reduction yields precisely `0 = Real.pi * ((m-n : Z) : R)`; the unchanged nonzero-pi and cast-injectivity argument gives m=n. This does not shrink a weight, choose new data, change a cap, require transport equality or add geometric/class-conservation premises.

The actual failed strict receipt from run47860381531 has exit_code1 and a matching log hash; its error is precisely the uncollapsed constant singleton sums. The current successful Profiles root explicitly normalizes Fin1 before the same singleton lemma. This is bounded elaboration repair, not compiler evidence. Actual next-run fresh compilation/audits remain necessary, and neither original action is promoted here.

Exact input hashes and paths are recorded in `independent-review.json`. No Lean source, Git, CI or canonical blueprint state was changed in this review.
