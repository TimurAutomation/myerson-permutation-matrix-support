# Sharp permutation-matrix support of semi-magic matrices over the field of three elements

Manuscript DOI: [10.5281/zenodo.24794302](https://doi.org/10.5281/zenodo.24794302).

Statement reader of the accompanying English paper; not a separate publication.

## Abstract

Let beta(A) be the minimum number of distinct permutation matrices with nonzero coefficients needed to represent a semi-magic matrix A over the field of three elements F_3; all row and column sums of A have a common value.

We prove that the maximum beta(n,3) of beta(A) over matrices of order n equals ceil(4n/3) for every n >= 6.

Explicit extremal matrices give the lower bound.

For the upper bound we turn signed permutation lists into integer lifts, then into bipartite factors with integral capacities.

Category-preserving rounding treats the elementary cases; in the other cases a deficient cut constrains the repeated rows and guides an alternative signed construction.

The accompanying mathematical supplement proves the remaining cut-admission cases, including bounded arithmetic certificates for the exceptional small subsets.

We also obtain Myerson's bound beta(A) <= ceil(3n/2) in every positive order.

**Keywords:** semi-magic matrices; permutation matrix decomposition; finite fields; modulo 3; sparse linear combinations; Myerson's problem.

[en](README.en.md) · [ru](README.ru.md) · [ja](README.ja.md) · [es](README.es.md) · [zh-Hans](README.zh-Hans.md) · [zh-Hant](README.zh-Hant.md)

[English article](../Article.en.pdf) · [Mathematical supplement](../Supplement.en.pdf) · [Formal verification](../VERIFICATION.md)

In these statements M(n)=β(n,3). A line is a row or column. Signed lists count signed permutation-matrix occurrences. In Lemmas 5–6 the budgets are nonnegative integers with P−Q ≡ s (mod 3), where s is the common sum. The selection is binary and zero on zero cells of A (fractional in the rounding argument); dℓ counts selections on line ℓ and yℓ counts those on residue-two cells. The repairs U,V each have matching total row/column mass. Define μ(0)=0, μ(1)=2, μ(2)=1, and tℓ=(sum of μ(Aᵢⱼ) on line ℓ + P−Q)/3. Lemma 6 requires the stated marked-row, residual-degree and column-cap premises. Unless stated otherwise, A is a semi-magic matrix over F₃. For a permutation σ, Pσ has a one at (i,σ(i)) and zero elsewhere. P and Q count positive and negative occurrences, respectively.

## Statements

### 1. Theorem — Exact worst-case permutation support over $\mathbb{F}_3$

[Article page 1](../Article.en.pdf#page=1)

For every integer $n\ge6$,


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactSupportSolutionDev.lean#L6) — Exact theorem configured for independent Comparator verification (accepted proof export).

### 2. Lemma — Signed representation

[Article page 2](../Article.en.pdf#page=2)

For nonnegative integers $P,Q$, a representation by exactly $P$ positive and $Q$ negative permutation occurrences exists if and only if there are nonnegative integer matrices $p,q$ with respective constant integer line sums $P,Q$ and $p-q\equiv A\pmod3$. The minimum length of a signed list equals $\beta(A)$.

[`signed_lift_iff`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L548) · [`signed_to_field_support`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1876) — Integer lift and conversion from signed lists to field support (the reverse conversion is in the article).

### 3. Lemma — Category-preserving rounding

[Article page 3](../Article.en.pdf#page=3)

Suppose $x_{ij}\in[0,1]$ are rational, their row and column sums are integers, and each cell has one of finitely many categories. There is a binary matrix $X$ with the same line sums such that each category subtotal on each line is either the floor or the ceiling of its fractional subtotal. A cell with $x_{ij}=0$ or $1$ retains that value.

[`category_round`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L852) — Member of accepted solution export; not necessarily a separate verification target

### 4. Lemma — Zero common sum

[Article page 4](../Article.en.pdf#page=4)

If the common sum is zero, then $\beta(A)\le2\left\lceil 2n/3\right\rceil$.

[`zero_lift`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L440) — Member of accepted solution export; not necessarily a separate verification target

### 5. Lemma — Exact repair profile

[Article page 4](../Article.en.pdf#page=4)

The signed lists of lengths $P,Q$ exist if and only if there are such a selection and nonnegative integer line profiles $U,V$, each separately balanced between rows and columns, satisfying


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L2106) — Related source only; not a declaration in the accepted solution export

### 6. Lemma — Repeated-row completion

[Article page 5](../Article.en.pdf#page=5)

Suppose $h>0$ rows share the same nonzero word, equal to two on a column set $C$ and one on its complement. Fix balanced integral repair profiles with zero repairs on these $h$ rows. Suppose the marked (other) rows have fractional selections meeting their line constraints, and let $D_j$ be the remaining column selection degree after subtracting their contributions from the required degree in (1). If $0\le D_j\le h$, the marked selections plus the remaining residue-two loads fit the column caps, and


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


where $t_R$ is the common repeated-row target, then a signed representation with the prescribed budgets exists.

[`complete_scaled`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/UniformCompletionDev.lean#L112) — Scaled completion for common sum one; the article states the general rational version.

### 7. Proposition — Sharp lower-bound witnesses

[Article page 5](../Article.en.pdf#page=5)

For every $n\ge6$ there is a semi-magic matrix with $\beta(A)\ge\left\lceil 4n/3\right\rceil$.

[`field_lower`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7546) · [`lower_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L768) — Field lower bound and signed-list witnesses.

### 8. Lemma — Two matchings

[Article page 7](../Article.en.pdf#page=7)

Suppose $n\ge4$ and the common sum is one. There are permutations $\sigma,\tau$ such that $W=P_\sigma+P_\tau$, as an integer matrix, satisfies $W_{ij}\le1$ on residue-two cells. If $W_{ij}>0$ at a zero cell, both its row and its column have another zero.

[`allowed_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L7116) · [`second_matching`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L47) — First and second matchings, respectively.

### 9. Proposition — Upper bound in residue class one

[Article page 7](../Article.en.pdf#page=7)

If $n=3m+1$ with $m\ge2$, then every semi-magic $A$ satisfies $\beta(A)\le4m+2$.

[`modOne_within`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L467) · [`sharp_modOne`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L502) — Complete signed upper bound and the field result.

### 10. Lemma — Order $3m+2$

[Article page 8](../Article.en.pdf#page=8)

For $m\ge2$, every semi-magic matrix of order $3m+2$ has a signed list of length at most $4m+3$.

[`sharp_modTwo`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ModOneDev.lean#L511) · [`sharp_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/FinalDev.lean#L772) — Complete field bound; split nonzero coefficients into signed occurrences as in Lemma 2.

### 11. Lemma — Order divisible by three, common sum one

[Article page 9](../Article.en.pdf#page=9)

For $m\ge2$, every matrix of order $3m$ whose common sum is one has a signed representation of length at most $4m$.

[`global_sharp`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L61) · [`backward_one_complete`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/ExactGlobalDev.lean#L56) · [`signed_or_directional_all`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/SmallDirectionalDev.lean#L94) — Full global result, terminal backward branch, and initial reduction; the field upper bound gives the signed list by Lemma 2.

### 12. Corollary — Myerson's bound in all positive orders

[Article page 11](../Article.en.pdf#page=11)

For every positive integer $n$ and every semi-magic matrix $A$ of order $n$ over $\mathbb{F}_3$, $\beta(A)\le\left\lceil 3n/2\right\rceil$.

[`myerson_upper`](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/LowerBase22.lean#L1921) — Related source only; not a declaration in the accepted solution export

This work was carried out with substantial assistance from GPT-6.2.
