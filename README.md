# Sharp permutation-matrix support of semi-magic matrices over the field of three elements

## Myerson's permutation matrix problem

For an n×n matrix over the field of three elements (F₃, or arithmetic modulo 3), suppose every row and column has the same sum. Let β(A) be the minimum number of **distinct permutation matrices with nonzero field coefficients** in a linear combination equal to A, and let β(n,3) be the maximum of β(A) over such matrices.

**Theorem.** For every integer n ≥ 6, β(n,3) = ceil(4n/3). The upper bound holds for every semi-magic matrix; an explicit lower-bound construction shows it cannot be improved. This answers and sharpens [Gerry Myerson's question of 11 August 2025](https://mathoverflow.net/a/499014), which asks for the bound ceil(3n/2). The latter holds in every positive order; the sharp formula is asserted only for n ≥ 6.

Leep and Myerson introduced β(n,q) and established β(n,q) ≤ (q−1)n and β(4,3)=6 in [Marriage, Magic, and Solitaire](https://doi.org/10.2307/2589146), §9. See the article for the precise literature comparison and limitations.

- [Article (PDF)](article.pdf) · [TeX source](article.tex)
- [Exact theorem statement](ExactSupportChallengeDev.lean) · [Complete proof](ExactSupportSolutionDev.lean)
- [Verification and scope](VERIFICATION.md) · [Bibliographic metadata](article-metadata.json)

The article gives classical arguments for the lower bound and several upper-bound branches. Two lengthy cut-construction branches are presented through explicit reductions to machine-checked statements, not represented as fully printed classical proofs.

## Extremal constructions

![Three sharp matrices over F3: orders 6, 7, 8, common sums 0, 1, 2, exact supports 8, 10, 11](assets/extremal-matrices.svg)

These are the three lower-bound families at their first orders, as illustrated in Figure 2 of the [versioned article](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v1.0.1/article.pdf). The universal upper bound and lower-bound proof establish the exact support values; the pictured cases alone do not prove the theorem.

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

The original problem is due to Gerry Myerson. Mathematical development and Lean formalization were carried out with substantial assistance from GPT-6.2. Manuscript author and repository maintainer: [Timur Bakhodirkhodzhaev](https://orcid.org/0009-0009-0068-8582). Version 1.0.1, dated 3 December 2026; editorial revision of [v1.0.0](https://github.com/TimurAutomation/myerson-permutation-matrix-support/tree/v1.0.0). Three scientific figures explain the rounding network, extremal constructions and complete case coverage. The mathematical theorem and formal proof are unchanged. Cite the manuscript using [BibTeX](CITATION.bib) or [Citation File Format](CITATION.cff). The article is a preprint; the complete formal proof is available for independent examination.

## Stable citation and related work

[Version 1.0.1 release](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.1) · [Versioned PDF](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v1.0.1/article.pdf) · [Pinned BibTeX](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/9d451a6db26de444766d9028a0406528c2e67970/CITATION.bib) · [Research portfolio](https://github.com/TimurAutomation/mathematical-proofs). DOI not yet assigned; cite the versioned paper URL in the meantime.

## Licensing

The formal proof and supporting code are under [Apache-2.0](LICENSE); the article (article.tex and article.pdf) and original scientific figure in assets/ are under [CC BY 4.0](LICENSE-ARTICLE.txt). External dependencies retain their own licenses.
