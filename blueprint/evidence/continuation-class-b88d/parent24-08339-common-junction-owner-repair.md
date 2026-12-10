# Common junction original-clock readback compiler repair

Exact executed source: 08339cc922c79bb503d6c7310766b3c4ee02b303.
Run48658042119 / job149551094800 / attempt1.
Complete owner packet: f973f25f43127b13abc6f9bd373ce12a9a4eed2f.
Complete raw SHA256: 39cc263b7803a33061bc497b5872299ea3b9ed14fcb9e5698fc8e5f60e237dca.

Original source: JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCommonJunction.lean,
Git blob32cb402fc560ace43df8f9ce8952cb7688434da2.
Replacement: 68195e8de4fdd1a70fa2671515535eb863fd1833.

The complete diagnostic block reports four primary type mismatches, at source lines221,233,249,261, and one downstream axiom-guard cascade. No warning or other owner failure is present in the packet. The newly repaired DiscParentInterior root compiled cleanly. No strict fresh phase or acceptance is claimed for this failed run.

All four failures are the same original refinement readback: hOutside contains the original centre and scale at (psi o nu)(tau n), while the expected conclusion contains the refined packing's centre and scale at nu(tau n). The failed terms already retain the same original child, rad, probe, circle/rectangle and sign.

The replacement changes precisely the four occurrences
    simpa only [hChild] using hOutside
to
    simpa only [hChild,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside.
The refined packing projection definition and function-composition application expose the same original fields and same clock. The physical cut inequality or membership itself is unchanged.

Mechanical verification:
- exactly four old-expression occurrences;
- replacing those four expressions gives the complete replacement file byte-for-byte;
- the entire public proposition before the proof is byte-identical;
- all imports, section variables, options, guards and every other proof byte are unchanged.

This candidate was first saved by claims_audit during crossed assignment messages. The current owner independently fetched the exact original, replacement and complete diagnostic packet, checked all four targets, and adopts that same replacement without creating a divergent repair. No branch or production inventory was mutated by this agent.

Status: source repair reviewed against complete diagnostics; next strict compiler run remains required.
