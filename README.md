# Sharp permutation-matrix support of semi-magic matrices over the field of three elements

For every integer n ≥ 6, the maximum, over semi-magic matrices of order n over F₃, of the minimum number of distinct permutation matrices with nonzero coefficients needed to represent the matrix equals ceil(4n/3). This answers and sharpens [Myerson's question](https://mathoverflow.net/a/499014). His bound ceil(3n/2) holds for every positive order; the sharp formula is asserted only for n ≥ 6.

## Read the mathematics

- [Article](Article.en.pdf) — 11 pages, including the main theorem, extremal constructions, common proof tools and proof outlines.
- [Mathematical supplement](Supplement.en.pdf) — 48 pages, completing the detailed classical arguments. Both documents are parts of one scientific work.
- [TeX article](article.tex) and [TeX supplement](supplement.tex).
- [Arithmetic checker](verify-small-cuts.py): from this directory run `python3 verify-small-cuts.py` (or pass the TeX path explicitly) to verify the displayed bounded arithmetic table. This is not a test of the universal theorem.

The article links directly to the supplement, which has its own proof roadmap and numbered sections. Keep the two PDFs together to follow relative PDF links; readers that block local file links can use the printed section letters and filenames.

## Build the PDFs

Use Tectonic (XeTeX) with the standard LaTeX packages amsmath, amssymb, amsthm, geometry and hyperref. From the source directory run `tectonic --untrusted article.tex` and `tectonic --untrusted supplement.tex`, then rename the generated `article.pdf` and `supplement.pdf` to `Article.en.pdf` and `Supplement.en.pdf`. From `translations/` compile `article.ru.tex` and `supplement.ru.tex` and rename the outputs to `Article.ru.pdf` and `Supplement.ru.pdf`. Keep each article and its matching supplement in the same directory; the compiled cross-document links use these exact names. The sources use Georgia for text and Consolas for monospaced text (where used), with the standard LaTeX mathematics fonts; these fonts must be installed on the host. The local cached Tectonic build has been tested; another operating system or font substitute has not been validated. Fonts are not distributed. PDF compilation is separate from Lean proof replay.

## Languages

Full Russian translation: [article](translations/Article.ru.pdf) (13 pages), [mathematical supplement](translations/Supplement.ru.pdf) (55 pages), and [TeX sources](translations/article.ru.tex) / [supplement source](translations/supplement.ru.tex). The English text remains the canonical manuscript. All six statement readers include the abstract and all twelve statements: [English](translations/README.en.md), [Русский](translations/README.ru.md), [日本語](translations/README.ja.md), [Español](translations/README.es.md), [简体中文](translations/README.zh-Hans.md), [繁體中文](translations/README.zh-Hant.md). Japanese, Spanish and the two Chinese variants are statement readers, not full paper translations.

## Verify the formal proof

See [verification](VERIFICATION.md) for the exact accepted source, versions, axiom checks, Comparator and independent kernel results. The entry point to the complete formal proof is [ExactSupportSolutionDev.lean](ExactSupportSolutionDev.lean); its immutable published source is [here](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6). No reader runtime is required. In the statement readers, the immutable GitHub source links identify the same Lean filenames and line numbers included in this archive; open the corresponding local file to read the declarations offline.

This edition (1.0.3, manuscript revised 8 December 2026) includes the mathematical article and supplement in English and Russian. The accepted formal proof uses the immutable v1.0.2 proof snapshot.

## Citation

[Scholarly article page](https://timurautomation.github.io/mathematical-proofs/myerson/) · [Manuscript release v1.0.3](https://github.com/TimurAutomation/myerson-permutation-matrix-support/releases/tag/v1.0.3).

Use [CITATION.cff](CITATION.cff) or [CITATION.bib](CITATION.bib). [Article metadata](publication/article-metadata.json) and [software metadata](codemeta.json) are also available. Cite manuscript version 1.0.3 and the unchanged public proof snapshot separately when reproducing it. Manuscript DOI: [10.5281/zenodo.24794302](https://doi.org/10.5281/zenodo.24794302).

## Attribution and licenses

Original problem: Gerry Myerson. Manuscript author and repository maintainer: [Timur Bakhodirkhodzhaev](https://orcid.org/0009-0009-0068-8582). This work was carried out with substantial assistance from GPT-6.2. The proof and supporting code are under [Apache-2.0](LICENSE); the article and supplement, including their scientific figures, are under [CC BY 4.0](LICENSE-ARTICLE.txt). External dependencies retain their own licenses; see [LICENSING.md](LICENSING.md).
