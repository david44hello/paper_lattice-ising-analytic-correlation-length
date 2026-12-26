# Any Nonzero Magnetic Field Makes the Lattice Ising Inverse Correlation Length Jointly Real Analytic Across All Temperatures

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TWLTR.KLZBN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25645429  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25631544

## Abstract

We consider the nearest-neighbor ferromagnetic Ising model on ℤ^d (d ≥ 2) at inverse temperature β > 0 and external magnetic field h ≠ 0, and study its directional inverse correlation length τ(β, h; s) = −lim (1/n) log ⟨σ₀; σ(⌊ns⌋)⟩ (as n → ∞) for s ∈ S^(d−1). We prove that (β, h, s) ↦ τ(β, h; s) is jointly real analytic on {(β, h) ∈ (0, ∞) × ℝ : h ≠ 0} × S^(d−1), at all temperatures below, at, and above the critical point. As a consequence, for every β > 0 and every direction s ∈ S^(d−1), the function h ↦ τ(β, h; s) is strictly increasing on (0, ∞). This answers the nonzero-field part of the first open problem in the survey of Ott and Velenik. The proof is short and avoids complexifying the transfer or Ruelle operator: it combines a complex-coupling Lee–Yang zero-free region with the two-constants theorem to control the pair function for complex (β, h), a fixed-cone cluster-weight comparison building on Ott's Ornstein–Zernike renewal theorem and Ott–Velenik memory percolation to continue the reciprocal Fourier–Laplace transform 1/Ĝ(β, h; ξ) uniformly in real (β, h), and an elementary cross lemma in several complex variables to pass from real to complex parameters.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length/tree/main/lean (2 compared headline statements—Theorem 1.1 and Corollary 4.2(i)—checked with lake comparator and nanoda 0.4.32). Theorem numbers follow version 1 (unchanged in version 2). All 12 numbered statements of the paper (Theorem 1.1, Lemmas 2.1–2.2, Proposition 2.3, Lemmas 3.1–3.3, Propositions 3.4–3.5, Lemma 4.1, and Corollary 4.2(i)–(ii)) are proved in IsingAnalyticMass/Paper/Statements.lean using only Lean's three standard axioms, with no custom Lean axioms, no cited axioms, no native_decide, and no sorry outside RegistryChallenge.lean: 3 statements (lemma_2_1, lemma_2_2, lemma_4_1) use no external hypothesis structures; 8 statements (including the 2 compared headline statements IsingAnalyticMass.Paper.theorem_1_1 and IsingAnalyticMass.Paper.corollary_4_2_i in RegistryChallenge.lean and comparator.json, plus proposition_2_3, lemma_3_1–lemma_3_3, and proposition_3_4–proposition_3_5) are proved given the inputs packaged in ExternalIsingInputs d (passed as theorem parameters: Lebowitz–Martin-Löf 1972 box covariance convergence without Gibbs-measure uniqueness, and Ott 2020 Theorems 1.2, 1.3, 2.2 and Lemmas 3.1–3.2), including three short steps of this paper's own proof taken as hypotheses (the passage from graph distance to lattice distance in ott_lem32_finite, the switch from nearest-point to floor lattice rounding in ott_thm12_tau_exists, and the fixed-parameter renewal upper bound derived from Ott's Theorem 2.2 in ott_thm22_renewal_at_u0 pre-packaging the Section 3.2 Proposition 3.4 Step 1 specialization; not formalized in Lean); and 1 uncompared statement (corollary_4_2_ii) is proved on (0, zf.beta_c) conditional on ZeroFieldExternalInputs d (d'Alimonte–Gassmann 2026 Corollary 1.4 and further zero-field hypotheses for any positive zf.beta_c satisfying them, without identifying zf.beta_c with the critical temperature). Background tools (FKG, Griffiths' second inequality, GHS, random-current switching, and the real-analytic implicit function theorem) are proved in Lean in IsingAnalyticMass/External/ (adapted under Apache-2.0 from Google DeepMind PaperLib). The 10 non-headline statements are proved in IsingAnalyticMass and omitted from the RegistryChallenge.lean comparison, with four parts of three non-compared statements proved in slightly weaker forms than printed: lemma_2_1 fixes dimension k before delta, lemma_3_1(i) proves and uses the intermediate sum bound of eq. (3.2) internally (SpinInterpolation.lean lines 824–830) while omitting it from the exported conclusion, lemma_3_1(ii)–(iii) are stated for induced nearest-neighbor subgraphs on V in Z^d, and lemma_3_2(i) states pointwise rather than uniform convergence on Q. Not formalized as separate Lean statements: Remark 3.6 and Section 1.4 ("What remains open").

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lattice-ising-analytic-correlation-length/

## Contents

- `paper/lattice_ising_analytic_correlation_length_v2.pdf`: the paper (v2, 20 pages).
- `paper/lattice_ising_analytic_correlation_length_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:59:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981559** (`2026-12-25 14:15:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 02:45:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981632** (`2026-12-26 03:16:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
