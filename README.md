# Sharp permutation-matrix support of semi-magic matrices over the field of three elements

**Timur Bakhodirkhodzhaev** · [ORCID](https://orcid.org/0009-0009-0068-8582) · [DOI](https://doi.org/10.5281/zenodo.25262539) · [Research page](https://timurautomation.github.io/mathematical-proofs/myerson/) · [Release v4.0.2](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v4.0.2)

For every integer n ≥ 6, the maximum, over semi-magic matrices of order n over F₃, of the minimum number of distinct permutation matrices with nonzero coefficients needed to represent the matrix equals ceil(4n/3). This answers and sharpens [Myerson's question](https://mathoverflow.net/a/499014). His bound ceil(3n/2) holds for every positive order; the sharp formula is asserted only for n ≥ 6.

At orders n = 3k+2, k >= 2, matrices with zero common sum and no more than four entirely nonzero rows and columns in total have beta(A) <= 4k+2; thus, a zero-common-sum matrix of this order with beta(A) = 4k+3 must have at least five such lines. The new result has a classical proof in the supplement and is not included in the existing formal verification.

## Read the mathematics

- [Article](Article.en.pdf) — 13 pages, including the main theorem, extremal constructions, common proof tools and proof outlines.
- [Mathematical supplement](Supplement.en.pdf) — 53 pages, completing the detailed classical arguments. Both documents are parts of one scientific work.
- [TeX article](article.tex) and [TeX supplement](supplement.tex).
- [Arithmetic checker](verify-small-cuts.py): from this directory run `python3 verify-small-cuts.py` (or pass the TeX path explicitly) to verify the displayed bounded arithmetic table. This is not a test of the universal theorem.

The article links directly to the supplement, which has its own proof roadmap and numbered sections. Keep the two PDFs together to follow relative PDF links; readers that block local file links can use the printed section letters and filenames.

## Build the PDFs

Use Tectonic (XeTeX) with the standard LaTeX packages amsmath, amssymb, amsthm, geometry and hyperref. From the source directory run `tectonic --untrusted article.tex` and `tectonic --untrusted supplement.tex`, then rename the generated `article.pdf` and `supplement.pdf` to `Article.en.pdf` and `Supplement.en.pdf`. From `translations/` compile `article.ru.tex` and `supplement.ru.tex` and rename the outputs to `Article.ru.pdf` and `Supplement.ru.pdf`. Keep each article and its matching supplement in the same directory; the compiled cross-document links use these exact names. The sources use Times New Roman for Russian text and Consolas for monospaced text (where used), with the standard LaTeX mathematics fonts; these fonts must be installed on the host. The local cached Tectonic build has been tested; another operating system or font substitute has not been validated. Fonts are not distributed. PDF compilation is separate from Lean proof replay.

## Languages

Full Russian translation: [article](translations/Article.ru.pdf) (15 pages), [mathematical supplement](translations/Supplement.ru.pdf) (61 pages), and [TeX sources](translations/article.ru.tex) / [supplement source](translations/supplement.ru.tex). The English text remains the canonical manuscript. All six statement readers include the abstract and all fifteen statements: [English](translations/README.en.md), [Русский](translations/README.ru.md), [日本語](translations/README.ja.md), [Español](translations/README.es.md), [简体中文](translations/README.zh-Hans.md), [繁體中文](translations/README.zh-Hant.md). Japanese, Spanish and the two Chinese variants are statement readers, not full paper translations.

## Normalized proof — 11 December 2026

Version 4.0.2 (16 December 2026). Concept [DOI](https://doi.org/10.5281/zenodo.24794301); preceding edition: [DOI](https://doi.org/10.5281/zenodo.25166345). Current edition: [DOI](https://doi.org/10.5281/zenodo.25262539). The exact maximum theorem is unchanged; Theorem 13 adds a structural obstruction.

FULL_VERIFICATION_PASS: 142/142 locked Lean sources; 1 configured formal target(s); three Comparator outcomes (positive accepted, wrong statement and admitted proof rejected). The existing stock and NanoDa acceptance is reused without a new replay. The challenge/control holes are intentional and are not dependencies of the proved entry point.

- Proof: [ExactSupportSolution.lean](ExactSupportSolution.lean)
- Independent specification: [ExactSupportChallenge.lean](ExactSupportChallenge.lean)
- Configuration: [verification/comparator-exact-support.json](verification/comparator-exact-support.json)
- [Exact source lock](source-lock.json)
- [Verification receipt and export manifest](verification-summary.json)
- Companion archive: [Proof exports](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v4.0.1/Myerson-Proof-Exports-v4.zip) (SHA-256 28b0abfea03b50750add970210881908cfbf987be219fbca647b974adef196b5).

The new classical theorem does not change the formal verification scope; the exact accepted Lean source lock and Comparator configurations remain unchanged. Historical independent-kernel and dependency-graph results are not newly claimed for this packet.

## Citation

Cite version 4.0.2 using [CITATION.cff](CITATION.cff) or [BibTeX](CITATION.bib); [DOI](https://doi.org/10.5281/zenodo.25262539). The normalized proof is identified separately by its exact source lock and verification receipt.

[Source archive](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/download/v4.0.2/Myerson-Source-v4.0.2.zip) · [Zenodo](https://zenodo.org/records/25262539)

## Attribution and licenses

Original problem: Gerry Myerson. Manuscript author and repository maintainer: [Timur Bakhodirkhodzhaev](https://orcid.org/0009-0009-0068-8582). This work was carried out with substantial assistance from GPT-6.2. The proof and supporting code are under [Apache-2.0](LICENSE); the article and supplement, including their scientific figures, are under [CC BY 4.0](LICENSE-ARTICLE.txt). External dependencies retain their own licenses; see [LICENSING.md](LICENSING.md).

## Further exact results

For the specified mixed-row family of order n = 3k+2, the minimum is 4k+3 exactly when there are no zero rows or the larger nonzero row type occurs more than 2k+1 times; otherwise it is 4k+2. For n = 3k+1 an explicit matrix of defect two has max-line Hamming distance at least ceil((n−1)/2) from every extremizer. These are classical results, outside the existing formal verification.

[Mixed-row proof](Supplement.en.pdf#mixed-row-proof) · [Inverse-stability obstruction](Supplement.en.pdf#inverse-line-proof)
