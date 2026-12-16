# 三元素有限體上半幻方矩陣的置換矩陣分解之支撐數的精確界

2026年12月16日 · 上一公開版本: [DOI](https://doi.org/10.5281/zenodo.25166345) · [DOI](https://doi.org/10.5281/zenodo.25262539).

同一英文論文的標題、摘要與全部數學命題的正體中文譯文，並非獨立論文。

## 摘要

設 beta(A) 為在三元素有限體 F_3 上表示半幻方矩陣 A 所需的互不相同的置換矩陣的最少數目，其中各項係數均非零，且 A 的所有橫列和與直行和具有同一個值。

我們證明，對每個整數 n >= 6，所有 n 階此類矩陣的 beta(A) 的最大值 beta(n,3) 等於 ceil(4n/3)。

顯式的極值矩陣給出下界。

為了得到上界，我們將帶符號的置換矩陣列表轉換為整數提升，再轉換為具有整數容量的二分圖因子。

保持類別的捨入處理基本情形；在其他情形中，存在虧缺的割對重複橫列施加限制，並引導另一種帶符號的構造。

隨附的數學補充資料證明其餘的割可行性情形，包括對例外小子集的有界算術驗證。

我們也得到 Myerson 的上界 beta(A) <= ceil(3n/2)，適用於每個正整數階數。

**關鍵詞:** 半幻方矩陣; 置換矩陣分解; 有限體; 模3; 稀疏線性組合; Myerson問題.

[en](README.en.md) · [ru](README.ru.md) · [ja](README.ja.md) · [es](README.es.md) · [zh-Hans](README.zh-Hans.md) · [zh-Hant](README.zh-Hant.md)

[英文論文](../Article.en.pdf) · [數學補充資料](../Supplement.en.pdf) · [形式化驗證](../VERIFICATION.md)

以下 M(n)=β(n,3)。線表示橫列或直行。帶符號串列計算置換矩陣的正負號出現項。引理5–6的預算為非負整數，P−Q ≡ s (mod 3)，s 為共同和。選擇為二元，且在 A 的零儲存格上為零（捨入論證中為分數選擇）；dℓ 為線 ℓ 上的選擇數，yℓ 為其中餘數為二的選擇數。各修補剖面 U,V 的橫列總量與直行總量相等。令 μ(0)=0, μ(1)=2, μ(2)=1，tℓ=(線 ℓ 上 μ(Aᵢⱼ) 的和 + P−Q)/3。引理6要求所列標記橫列、剩餘選擇度及直行容量條件。 除非另有說明，A 是三元素有限體 F₃ 上的半幻方矩陣。置換 σ 的置換矩陣 Pσ 在位置 (i,σ(i)) 取一，其餘位置取零。P 與 Q 分別表示正號項和負號項的出現次數。

## 數學命題

### 1. 定理 — 三元素有限體上的最大支撐數之精確值

[論文頁碼 1](../Article.en.pdf#page=2)

對每個整數 $n\ge6$，


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](../ExactSupportSolution.lean#L7) — Comparator 獨立驗證的確切目標定理（已接受的證明匯出）。

### 2. 引理 — 帶符號表示

[論文頁碼 2](../Article.en.pdf#page=2)

對非負整數 $P,Q$，存在恰含 $P$ 個正號置換矩陣出現項及 $Q$ 個負號置換矩陣出現項的表示，若且唯若存在非負整數矩陣 $p,q$，其各自的橫列和與直行和為常數整數 $P,Q$，且滿足 $p-q\equiv A\pmod3$。帶符號串列的最小長度等於 $\beta(A)$。

[`signed_lift_iff`](../LowerBase22.lean#L549) · [`signed_to_field_support`](../LowerBase22.lean#L1877) — 整數提升及從帶符號列表到域上支撐的轉換（反向轉換見正文）。

### 3. 引理 — 依類別捨入

[論文頁碼 3](../Article.en.pdf#page=3)

設 $x_{ij}\in[0,1]$ 為有理數，其橫列和與直行和均為整數，且每個儲存格屬於有限個類別之一。存在具有相同橫列和與直行和的二元矩陣 $X$，使每橫列、每直行中的各類別小計等於相應分數小計的下取整或上取整值。取值為 $x_{ij}=0$ 或 $1$ 的儲存格保持該值不變。

[`category_round`](../LowerBase22.lean#L853) — 屬於已接受解答匯出的宣告；不一定是獨立驗證目標

### 4. 引理 — 共同和為零

[論文頁碼 4](../Article.en.pdf#page=5)

若共同和為零，則 $\beta(A)\le2\left\lceil 2n/3\right\rceil$。

[`zero_lift`](../ModOne.lean#L441) — 屬於已接受解答匯出的宣告；不一定是獨立驗證目標

### 5. 引理 — 精確修補剖面

[論文頁碼 4](../Article.en.pdf#page=5)

長度分別為 $P,Q$ 的帶符號串列存在，若且唯若存在前述選擇以及非負整數的橫列與直行修補剖面 $U,V$，各剖面的橫列總量與直行總量分別相等，並滿足


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](../LowerBase22.lean#L2107) — 相關原始碼；不是已接受解答匯出中的宣告

### 6. 引理 — 重複橫列的補全

[論文頁碼 5](../Article.en.pdf#page=6)

設 $h>0$ 個橫列具有相同且無零元素的字，在直行集合 $C$ 上取二，在其補集上取一。固定平衡的整數修補剖面，使這 $h$ 個橫列上的修補量為零。設標記橫列（其餘橫列）具有滿足各自橫列限制的分數選擇，令 $D_j$ 為從 (1) 中所需直行選擇度扣除這些貢獻後剩餘的直行選擇度。若 $0\le D_j\le h$，標記選擇與剩餘的餘數二負載符合直行容量上界，且


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


其中 $t_R$ 為重複橫列的共同目標值，則存在符合指定預算的帶符號表示。

[`complete_scaled`](../UniformCompletion.lean#L113) — 公共和為一時的縮放補全；正文給出一般有理數版本。

### 7. 命題 — 達到精確下界的例子

[論文頁碼 5](../Article.en.pdf#page=6)

對每個 $n\ge6$，存在滿足 $\beta(A)\ge\left\lceil 4n/3\right\rceil$ 的半幻方矩陣。

[`field_lower`](../LowerBase22.lean#L7547) · [`lower_all`](../LowerBase22.lean#L769) — 域上的下界及帶符號列表的見證。

### 8. 引理 — 兩個匹配

[論文頁碼 7](../Article.en.pdf#page=8)

設 $n\ge4$ 且共同和為一。存在置換 $\sigma,\tau$，使整數矩陣 $W=P_\sigma+P_\tau$ 在餘數為二的儲存格上滿足 $W_{ij}\le1$。若零儲存格上 $W_{ij}>0$，則該儲存格所在的橫列及直行都另有一個零。

[`allowed_matching`](../LowerBase22.lean#L7117) · [`second_matching`](../ModOne.lean#L48) — 分別為第一次和第二次匹配。

### 9. 命題 — 餘數類一的上界

[論文頁碼 7](../Article.en.pdf#page=8)

若 $n=3m+1$ 且 $m\ge2$，則每個半幻方矩陣 $A$ 均滿足 $\beta(A)\le4m+2$。

[`modOne_within`](../ModOne.lean#L468) · [`sharp_modOne`](../ModOne.lean#L503) — 完整的帶符號上界及域上的結果。

### 10. 引理 — 階數 3m+2

[論文頁碼 8](../Article.en.pdf#page=9)

對 $m\ge2$，每個 $3m+2$ 階半幻方矩陣均有長度至多為 $4m+3$ 的帶符號串列。

[`sharp_modTwo`](../ModOne.lean#L512) · [`sharp_all`](../Final.lean#L773) — 域上的完整上界；由引理2轉換為帶符號列表。

### 11. 引理 — 階數為三的倍數且共同和為一

[論文頁碼 9](../Article.en.pdf#page=10)

對 $m\ge2$，每個共同和為一的 $3m$ 階矩陣均具有長度至多為 $4m$ 的帶符號表示。

[`global_sharp`](../ExactGlobal.lean#L62) · [`backward_one_complete`](../ExactGlobal.lean#L57) · [`signed_or_directional_all`](../SmallDirectional.lean#L95) — 完整的全局結果、最後的反向情形和初始歸約；由引理2將域上的上界轉換為帶符號列表。

### 12. 推論 — 所有正整數階數的 Myerson 上界

[論文頁碼 11](../Article.en.pdf#page=12)

對每個正整數 $n$ 和每個半幻方矩陣 $A$（階數 $n$，定義於體 $\mathbb{F}_3$ 上），均有 $\beta(A)\le\left\lceil 3n/2\right\rceil$。

[`myerson_upper`](../LowerBase22.lean#L1922) — 相關原始碼；不是已接受解答匯出中的宣告

### 13. 全非零行與列的限制

設 $A$ 是 $\mathbb F_3$ 上階數為 $n=3k+2$ 的矩陣，其中 $k\ge2$，並且行和與列和的共同值為零。如果不含零元素的行與列合計至多四條，則 $\beta(A)\le4k+2$。特別地，如果 $\beta(A)=4k+3$，這類行與列合計至少五條。

[論文中的定理](../Article.en.pdf#page=12) · [數學補充材料中的經典證明](../Supplement.en.pdf#full-line-proof)

本研究在 GPT-6.2 的大量協助下完成。

### 14. 定理 — 3k+2 階混合行

設 $n=3k+2$, $k\ge2$。$A$ 的各行為 $a$ 個 $(1,\ldots,1,2)$、$b$ 個 $(2,\ldots,2,1)$ 和 $z$ 個零行，其中 $a,b>0$, $a+b+z=n$, $a\equiv b\pmod3$。若 $z=0$ 或 $\max(a,b)>2k+1$，則 $\beta(A)=4k+3$；否則 $\beta(A)=4k+2$。重排行列、轉置及整體取負均不改變結論。

[英文論文中的陳述](../Article.en.pdf#page=12) · [英文補充資料中的經典證明](../Supplement.en.pdf#mixed-row-proof)

### 15. 定理 — 最大行列漢明距離下的逆穩定性

設 $n=3k+1$, $k\ge2$，並令 $A$ 由 $(1,\ldots,1,0)$、$(2,\ldots,2,0)$ 和 $n-2$ 個零行組成。則 $\beta(A)=4k$。對任意達到 $n$ 階精確最大值的矩陣 $B$，不論共同總和為何，對應行與列的最大漢明距離滿足 $d_{\mathrm{line}}(A,B)\ge\lceil(n-1)/2\rceil$。

[英文論文中的陳述](../Article.en.pdf#page=13) · [英文補充資料中的經典證明](../Supplement.en.pdf#inverse-line-proof)
