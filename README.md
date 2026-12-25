# Any Nonzero Magnetic Field Makes the Lattice Ising Inverse Correlation Length Jointly Real Analytic Across All Temperatures

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/TWLTR.KLZBN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25631545  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25631544

## Abstract

We consider the nearest-neighbor ferromagnetic Ising model on ℤ^d (d ≥ 2) at inverse temperature β > 0 and external magnetic field h ≠ 0, and study its directional inverse correlation length τ(β, h; s) = −lim (1/n) log ⟨σ₀; σ(⌊ns⌋)⟩ (as n → ∞) for s ∈ S^(d−1). We prove that (β, h, s) ↦ τ(β, h; s) is jointly real analytic on {(β, h) ∈ (0, ∞) × ℝ : h ≠ 0} × S^(d−1), at all temperatures below, at, and above the critical point. As a consequence, for every β > 0 and every direction s ∈ S^(d−1), the function h ↦ τ(β, h; s) is strictly increasing on (0, ∞). This answers the nonzero-field part of the first open problem in the survey of Ott and Velenik. The proof is short and avoids complexifying the transfer or Ruelle operator: it combines a complex-coupling Lee–Yang zero-free region with the two-constants theorem to control the pair function for complex (β, h), a fixed-cone cluster-weight comparison building on Ott's Ornstein–Zernike renewal theorem and Ott–Velenik memory percolation to continue the reciprocal Fourier–Laplace transform 1/Ĝ(β, h; ξ) uniformly in real (β, h), and an elementary cross lemma in several complex variables to pass from real to complex parameters.

## Contents

- `paper/lattice_ising_analytic_correlation_length_v1.pdf`: the paper (v1, 20 pages).
- `paper/lattice_ising_analytic_correlation_length_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:59:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981559** (`2026-12-25 14:15:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
