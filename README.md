# Sharp permutation-matrix support of semi-magic matrices over the field of three elements

## Myerson's permutation matrix problem

For an n×n matrix over the field of three elements (F₃, or arithmetic modulo 3), suppose every row and column has the same sum. Let β(A) be the minimum number of **distinct permutation matrices with nonzero field coefficients** in a linear combination equal to A, and let β(n,3) be the maximum of β(A) over such matrices.

**Theorem.** For every integer n ≥ 6, β(n,3) = ceil(4n/3). The upper bound holds for every semi-magic matrix; an explicit lower-bound construction shows it cannot be improved. This answers and sharpens [Gerry Myerson's question of 11 August 2025](https://mathoverflow.net/a/499014), which asks for the bound ceil(3n/2). The latter holds in every positive order; the sharp formula is asserted only for n ≥ 6.

Leep and Myerson introduced β(n,q) and established β(n,q) ≤ (q−1)n and β(4,3)=6 in [Marriage, Magic, and Solitaire](https://doi.org/10.2307/2589146), §9. See the article for the precise literature comparison and limitations.

- **Integrated manuscript v1.0.3 (article and three mathematical appendices, 59 pages):** [PDF](https://github.com/TimurAutomation/myerson-permutation-matrix-support-hexagon/blob/373d77502a6570043228590c2f01b87619e82f15/article.pdf) · [TeX source](https://github.com/TimurAutomation/myerson-permutation-matrix-support-hexagon/blob/373d77502a6570043228590c2f01b87619e82f15/article.tex) · [versioned manuscript repository](https://github.com/TimurAutomation/myerson-permutation-matrix-support-hexagon/tree/373d77502a6570043228590c2f01b87619e82f15).
- **Canonical proof and code release v1.0.2:** [article PDF](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v1.0.2/article.pdf) · [source archive](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v1.0.2/myerson-permutation-matrix-support-v1.0.2-final.zip) · [release and citation files](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.2).
- **Exact formal proof (unchanged):** [theorem statement](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportChallengeDev.lean) · [complete Lean proof](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean) · [verification and scope](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/VERIFICATION.md).
- [Bibliographic metadata for v1.0.2](article-metadata.json). The integrated manuscript is a presentation of the same mathematical work, not a second result or a new proof release.

The article gives classical arguments for the lower bound and several upper-bound branches. It includes a worked rounding example, a fixed-profile circulation criterion and a block diagram of the nested cut geometry. Two lengthy cut-construction branches are presented through explicit reductions to machine-checked statements, not represented as fully printed classical proofs.

## Extremal constructions

![Three sharp matrices over F3: orders 6, 7, 8, common sums 0, 1, 2, exact supports 8, 10, 11](assets/extremal-matrices.svg)

These are the three lower-bound families at their first orders, as illustrated in the article. The universal upper bound and lower-bound proof establish the exact support values; the pictured cases alone do not prove the theorem.

## Reproduction

Use Lean 4.36.0 and mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With Lean installed through elan, in this directory:

```sh
lake exe cache get
lake build ExactSupportSolutionDev
```

For the checkpointed source-only replay with an exact mathlib checkout and the Comparator/leanexport toolchain already installed, use:

```sh
python3 replay.py /path/to/mathlib exact-support --out /path/to/new-build --verify
```

Resume an interrupted run with the same arguments and `--resume`. Verify that the exports match the hashes in VERIFICATION.md. No precompiled proof objects are included. The challenge and deliberately false negative control contain statement placeholders and are not dependencies of the accepted solution.

## Attribution and citation

The original problem is due to Gerry Myerson. This work was carried out with substantial assistance from GPT-6.2. Manuscript author and repository maintainer: [Timur Bakhodirkhodzhaev](https://orcid.org/0009-0009-0068-8582).

For scientific citation, use the bibliographic metadata of the corresponding manuscript version. All released versions are preserved in the [release archive](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases). See the [research portfolio](https://github.com/TimurAutomation/mathematical-proofs) for related work.

## Licensing

The formal proof and supporting code are under [Apache-2.0](LICENSE); the article (article.tex and article.pdf) and original scientific figure in assets/ are under [CC BY 4.0](LICENSE-ARTICLE.txt). External dependencies retain their own licenses.
