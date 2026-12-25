# Which relationship survives a transformation?

[Research 041](README.md) · [Full seed audit](multiplier_audit.csv) · [Dual planes in the lab](../TriOcta_Lab/DUAL_PLANES.md)

**24 December 2026 · Follow-up to Hilmir and GPT’s observation.** At 45° and α = 0.20, the shared factor explains the particular rank changes in the archived spectral peak. It also supplies a concrete question to carry into Portal Geometry and Seed memory.

## One exception moves three ranks

Let S be the exported SpecPeak_tr reading and let c be the median of S₁₀₀/S₅₀ across the 100 paired seeds. In this cell c = 7.8602928931718825. For 99 pairs, the maximum absolute relative deviation from c is 2.71 × 10⁻¹⁴. They agree to 12 significant digits. Seed 5 has ratio 7.646275004745345, about 2.72% below c.

| Seed | Peak at 50 | Peak at 100 | Peak rank | Energy rank |
| ---: | ---: | ---: | --- | --- |
| 78 | 30.745811 | 241.671079 | 4 → 5 | 16 → 72 |
| 52 | 31.285670 | 245.914531 | 5 → 6 | 53 → 10 |
| 5 | 31.442915 | 240.421175 | 6 → 4 | 41 → 5 |
| 24 | 57.248214 | 449.987733 | 23 → 23 | 6 → 87 |

I replaced one final value at a time with c times that seed’s earlier measurement in a temporary copy. **Only replacing seed 5 restores all 100 earlier ranks.** Its hypothetical endpoint is 247.150521, which puts it back above both neighbors. The archive keeps the original value. Seed 24’s energy went from 690.641274 to 83,562.527925, a factor of 120.9926644.

![Observed rank changes and the effect of changing only seed 5 in a copy](../TriOcta_Lab/PlanarRanks.png)

A common multiplier preserves order and also preserves pairwise ratios. For two seeds i and j that both follow the same multiplier,

$$
\frac{S_i(100)}{S_j(100)}=\frac{S_i(50)}{S_j(50)}.
$$

One can therefore compare two readings without first knowing c. Equivalently, subtract the two log readings. This observation motivates testing scale-independent relationships. It does not identify the stored quantity, the Fourier mode, or why seed 5 differs. A selected maximum could change mode, but the archive has no values in the mode-index columns to test this.

The agreement criterion is explicit. For the eight increasing couplings at 45°, the counts within 10⁻¹² of the median ratio in relative terms are 96, 94, 72, 94, 0, 0, 99 and 77. This is a setting-dependent result discovered in the same data. A static seed-dependent factor multiplied by a common time-dependent envelope would produce the effect without requiring any new memory mechanism.

## Research question for the next comparisons

**Can a readout chosen before the test recover a relationship after the state changes, and can it tell which information arrived through an open connection?**

### Portal Geometry

The [earlier verification](../../../reconstruction/CODEX_PHASE3V_PORTAL_AND_12RING_VERIFICATION_v0.1.md) distinguishes historical amplitude feedback from the separate lifted model. It also distinguishes opposite J_eff from nonzero intrinsic Z_chiral. With conjugate starts, equal densities can make the two amplitude controls identical. Chirality opposition alone cannot establish a transmitted message.

For a future test, choose the portal variant first. Hold the receiver, timing and common drive fixed. Assign a donor-only perturbation after initialization, chosen independently of receiver ID. Compare open feedback, blocked feedback and a time-matched control replayed from another donor. Check that the intervention actually changes the receiver-facing signal. Record the signed response and an amplitude ratio or log contrast separately, with undefined values at zeros. Ask which donor perturbation can be recovered from the receiver after the input ends, alongside a separate score for retained receiver identity. Test unseen donor–receiver pairs. A shared clock and initialization alone should not solve the donor task.

### Seed memory

Use the [matched exchange and placement controls](../039_Exchange_and_Half_Turn/README.md). Freeze the chosen readout and calibration on training preparations. On held-out preparations compare absolute amplitude, scale-independent within-band contrasts and a directional readout that distinguishes reversal. Keep the reference measurement independent of the target label. Record how often small or zero denominators make the readout unusable.

Score origin identification and recovery of an independently imposed donor change separately. Repeat after closing exchange, after scrambling initial amplitude labels and with the matched blocked control. A readout that preserves origin while transmission stays at chance is evidence for distinguishability only. Both scores need to survive matched controls before inferring simultaneous retention and communication.

These are proposed tests. The current lab reanalyzes the archived measurements. No new portal feedback, exchange or production memory mechanism has been introduced.
