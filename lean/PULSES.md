# Restart pulses at every labelled center

[SIM02 report](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/SIM02_REPEATED_DRIVE_AND_RETAINED_STATE/publication/v0.1/SIM02_REPORT.md) · [PulseCheck.lean](TriOctagon/PulseCheck.lean) · [Earlier summary checks](SIM02.md)

The archived REPEATED arm contains a stronger result than a jump in the mean. For **each of eight centers**, at **each of four restarts**, the speed immediately after the restart exceeds 15 times that center's speed before it. It also exceeds 14 times its own speed at the end of the new block. This is a finite observation on the recorded population.

For restart \(n=200,400,600,800\), `pulse` compares \(S_n,S_{n+1},S_{n+200}\). The input consists of the 96 labelled velocity triples in those comparisons. The common unit \(2^{-70}\) represents all the saved components exactly. Lean compares integer squared norms with factors 225 and 196 and derives both strict inequalities for real Euclidean speed.

The same-phase test has an independent shortcut. Both exact equality and the paper's operational near-repeat require identical labelled bits. The five lists contain all 1,000 response words. Bit \(i\) has weight \(2^i\). The first list starts at \(S_1\), the second at \(S_{201}\). For every phase in every one of the seven cycle pairs, `no_match` proves the words differ. This covers all 1,400 comparisons directly, with no residual minima supplied as assumptions.

## Check the data boundary

Run `lake build TriOctagon.PulseCheck` for the proofs. To compare the embedded integers with the two pinned files, run `python check_sim02.py PATH_TO_SIM02_PUBLICATION_V0.1` from this directory with NumPy. [The extractor](check_sim02.py) checks file hashes, verifies the shared boundary, packs the bits and uses each component's exact integer ratio. It never replays the simulation. This optional provenance check is separate from Lean's proof on the extracted population.

The shared prefix and random checkpoint are inherited experimental premises. Nothing here predicts later recurrence or shows that repeating the frames improves memory.
