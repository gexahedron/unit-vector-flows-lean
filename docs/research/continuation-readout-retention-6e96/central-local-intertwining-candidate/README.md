# Local Hamiltonian first-jet covariance

This uncompiled candidate derives the finite geometric identity needed on the actual central collar. It localizes the existing production proof JainFirst/Floer/V4/PairExistence/SpatialTubeHamiltonianIntertwining.lean at 823065e09d10b0251c770b0f399ce9424fd15f50 (SHA256 ea76919bf3302d78700804210707e881d14010bbb9920e1b41cd8ec229f23447).

The original proof assumed physical coincidence and exact frame composition everywhere on the closed strip, even though its derivative argument only uses a neighborhood of z. This candidate keeps the original tube data, global coordinate smoothness/ball containment, nondegenerate form and actual pointwise residual zeros, and accepts physical coincidence and exact frame composition as source germs. Those geometric germs are supplied by the actual central preglue identities; no global equation for the preglue is implied.

The proof constructs the same partial chart and exact two frames. It obtains the same U'∘F=U neighborhood identity and R'=F∘R pointwise identity, and invokes the existing framedFirstJet_change theorem with the full product-rule derivative of F. The source has one public theorem and two private elementary chart lemmas. No desired operator estimate, inverse, constant-frame approximation, weight change or new coordinate recovery is introduced.

The continuation data at the central point, and the identification with the original continuation state derivative at C,x, still need an explicit adapter. This file alone proves neither that adapter nor the completed partition, component inverse or final sliced inverse. It is excluded from production and contribution manifests pending independent review and checked compilation. The full action remains Open.
