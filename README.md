# Verified Groth–Kohlweiss One-out-of-Many Proofs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-groth-kohlweiss/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-groth-kohlweiss/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *One-out-of-Many Proofs: Or How to Leak a Secret and Spend a Coin* by Jens Groth and Markulf Kohlweiss (EUROCRYPT 2015, LNCS 9057, pp. 253–280 / [IACR ePrint 2014/764](https://eprint.iacr.org/2014/764)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Groth–Kohlweiss (GK15)** (29 machine-checked declarations across 4 modules, kernel trust level 0):

- **Binary `Σ`-Protocol Gate (`BitSigmaConstraint.lean`)**: Formalizes `f_j = ℓ_j * x + a_j` and the verification polynomial `f_j * (x - f_j) = x^2 * ℓ_j * (1 - ℓ_j) + x * a_j * (1 - 2 ℓ_j) - a_j^2`, proving completeness for `ℓ_j ∈ {0, 1}` and extraction of `ℓ_j * (1 - ℓ_j) = 0` from three challenges.
- **Tensor-Product Kronecker Polynomials (`KroneckerProductPoly.lean`)**: Formalizes `p_k(x) = ∏_{j=1}^n f_{j, k_j}(x)` (explicit `N = 4` and `N = 8` expansions over `[CommRing R]`), proving that the `x^n` coefficient equals `1` at the prover's secret index `k = ℓ` and `0` at all `N - 1` other indices while all lower-degree errors collect into `n` degree-`< n` coefficients.
- **Logarithmic Commitment Cancellation (`CommitmentCancellation.lean`)**: Proves the homomorphic verification equation `∑_{k < N} p_k(x) C_k - ∑_{d < n} x^d D_d = Com(0; z_d)` whenever `C_ℓ = Com(0; r)`, compressing `N = 2^n` ring commitments into `O(n)` proof elements.
- **`(n + 1)`-Special-Soundness Extractor (`SpecialSoundnessNPlusOne.lean`)**: Proves division-free Vandermonde extraction over `[CommRing R]` for `n = 2` (3 transcripts) and `n = 3` (4 transcripts) using explicit pairwise difference units.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Quadratic bit-opening response `f_j(x) = ℓ_j x + a_j` and degree-2 bitness enforcement | `bitResp_quad_identity`, `bitResp_quad_of_zero`, `bitResp_quad_of_one`, `bit_quad_coeff_of_bit`, `bitResp_complement_sum`, `bit_sigma_three_challenge_extract`, `bit_idempotent_of_mul_complement`, `bit_square_of_three_challenges` | [`BitSigmaConstraint.lean`](VerifiedGrothKohlweiss/BitSigmaConstraint.lean) |
| Logarithmic tensor-product polynomials `p_k(x)` and leading `x^n` Kronecker-delta isolation | `selFactor_complement_sum`, `gk_two_bit_sum_all_four`, `gk_three_bit_sum_all_eight`, `selFactor_linear`, `leadBit_mul`, `indicator_mul_lead`, `leadBit_mul3`, `gk_two_bit_kronecker_degree2`, `gk_three_bit_kronecker_degree3` | [`KroneckerProductPoly.lean`](VerifiedGrothKohlweiss/KroneckerProductPoly.lean) |
| Homomorphic ring-commitment linear combination cancelling lower-degree noise terms `D_d` | `pedCom_add`, `pedCom_smul`, `gk_zero_commitment_blind_hom`, `sum_mul_const`, `mul_sum_const`, `sum_sum_comm`, `pedCom_zero_sum_smul`, `gk_commitment_linear_cancellation` | [`CommitmentCancellation.lean`](VerifiedGrothKohlweiss/CommitmentCancellation.lean) |
| `(n + 1)`-challenge Vandermonde extraction recovering the zero-commitment witness at index `ℓ` | `gk_n1_two_challenge_extract`, `gk_n2_three_challenge_extract`, `gk_n3_four_challenge_extract`, `gk_nonunit_challenge_soundness_witness` | [`SpecialSoundnessNPlusOne.lean`](VerifiedGrothKohlweiss/SpecialSoundnessNPlusOne.lean) |

Total machine-checked declarations audited: **29** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of Groth–Kohlweiss one-out-of-many `Σ`-proofs, two algebraic problems surfaced and were formally solved:

1. **Porting `(n + 1)`-Special-Soundness Beyond Prime-Order Fields ([`SpecialSoundnessNPlusOne.lean`](VerifiedGrothKohlweiss/SpecialSoundnessNPlusOne.lean))**:
   - **Open Problem During Verification**: GK15's original extraction proof inverts an `(n + 1)`-point Vandermonde matrix over `ℤ_p`, which breaks when GK15's Kronecker polynomial technique is instantiated over RSA/class-group or cyclotomic lattice commitments containing zero divisors (`gk_nonunit_challenge_soundness_witness`).
   - **Our Solution**: We construct division-free `(n + 1)`-transcript extractors (`gk_n1_two_challenge_extract`, `gk_n2_three_challenge_extract`, `gk_n3_four_challenge_extract`) over an arbitrary `[CommRing R]` under explicit pairwise unit-difference hypotheses.
2. **Half-Bandwidth Response Compression via `f_{j,0} := x - f_{j,1}` ([`KroneckerProductPoly.lean`](VerifiedGrothKohlweiss/KroneckerProductPoly.lean), [`CommitmentCancellation.lean`](VerifiedGrothKohlweiss/CommitmentCancellation.lean))**:
   - **Open Problem During Verification**: Paper proofs elide the combinatorial algebra showing that setting `f_{j,0} := x - f_{j,1}` preserves degree-`n` cancellation across all `N = 2^n` ring slots simultaneously without leaking the active index `ℓ`.
   - **Our Solution**: We mechanize the exact partition-of-unity sum identities (`gk_two_bit_sum_all_four`, `gk_three_bit_sum_all_eight`) and prove linear cancellation of all low-degree garbage commitments (`gk_commitment_linear_cancellation`).

## Scope

This repository mechanizes the binary `Σ`-constraint, Kronecker tensor-product polynomial expansion, homomorphic commitment cancellation, and `(n + 1)`-special-soundness extraction of Groth–Kohlweiss (EUROCRYPT 2015). Computational binding of Pedersen commitments and SHVZK simulator transcript distributions remain analytical assumptions outside this formalization.

## Axiom Audit

[`VerifiedGrothKohlweiss/Audit/Axioms.lean`](VerifiedGrothKohlweiss/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedGrothKohlweiss/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_gk15,
  author       = {Xu, Hao},
  title        = {{Verified Groth--Kohlweiss}: A {Lean~4} Formalization of Logarithmic One-out-of-Many {$\Sigma$}-Proofs},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-groth-kohlweiss}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *One-out-of-Many Proofs: Or How to Leak a Secret and Spend a Coin* by Jens Groth and Markulf Kohlweiss (EUROCRYPT 2015, LNCS 9057, pp. 253–280 / [IACR ePrint 2014/764](https://eprint.iacr.org/2014/764)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
