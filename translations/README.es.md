# Cota exacta del soporte de matrices de permutación en matrices semimágicas sobre el cuerpo de tres elementos

16 de diciembre de 2026 · Publicación anterior: [DOI](https://doi.org/10.5281/zenodo.25166345) · [DOI](https://doi.org/10.5281/zenodo.25262539).

Traducción del título, resumen y todos los enunciados del artículo en inglés; no es una publicación independiente.

## Resumen

Sea beta(A) el número mínimo de matrices de permutación distintas con coeficientes no nulos necesarias para representar una matriz semimágica A sobre el cuerpo de tres elementos F_3; todas las sumas de filas y columnas de A tienen un valor común.

Demostramos que, para todo entero n >= 6, el máximo beta(n,3) de beta(A) sobre las matrices de orden n es igual a ceil(4n/3).

Las matrices extremales explícitas proporcionan la cota inferior.

Para obtener la cota superior, transformamos las listas de matrices de permutación con signo en levantamientos enteros y luego en factores bipartitos con capacidades enteras.

El redondeo que conserva las categorías trata los casos elementales; en los demás casos, un corte deficitario restringe las filas repetidas y guía una construcción alternativa con signo.

El suplemento matemático adjunto demuestra los casos restantes de admisibilidad de cortes, incluidas las comprobaciones aritméticas acotadas para los subconjuntos pequeños excepcionales.

También obtenemos la cota de Myerson beta(A) <= ceil(3n/2) para todo orden entero positivo.

**Palabras clave:** matrices semimágicas; descomposición en matrices de permutación; cuerpos finitos; módulo 3; combinaciones lineales dispersas; problema de Myerson.

[en](README.en.md) · [ru](README.ru.md) · [ja](README.ja.md) · [es](README.es.md) · [zh-Hans](README.zh-Hans.md) · [zh-Hant](README.zh-Hant.md)

[Artículo en inglés](../Article.en.pdf) · [Suplemento matemático](../Supplement.en.pdf) · [Verificación formal](../VERIFICATION.md)

En los enunciados M(n)=β(n,3). Una línea es una fila o columna. Las listas con signo cuentan apariciones positivas y negativas de matrices de permutación. En los lemas 5–6 los presupuestos son enteros no negativos con P−Q ≡ s (mod 3), donde s es la suma común. La selección es binaria y nula en las celdas nulas de A (fraccionaria en el argumento de redondeo); dℓ cuenta las selecciones en la línea ℓ e yℓ las de residuo dos. Cada perfil U,V tiene igual masa total de filas y columnas. Definimos μ(0)=0, μ(1)=2, μ(2)=1 y tℓ=(suma de μ(Aᵢⱼ) en la línea ℓ + P−Q)/3. El lema 6 exige las hipótesis indicadas sobre filas marcadas, grados residuales y cotas de columna. Salvo indicación contraria, A es una matriz semimágica sobre F₃. Para una permutación σ, Pσ tiene un uno en la celda (i,σ(i)) y ceros en las demás. P y Q cuentan las apariciones positivas y negativas, respectivamente.

## Enunciados matemáticos

### 1. Teorema — soporte máximo exacto sobre F₃

[Página del artículo 1](../Article.en.pdf#page=2)

Para todo entero $n\ge6$,


$$
M(n)=\beta(n,3)=\left\lceil \frac{4n}{3}\right\rceil.
$$

[`Myerson.exact_support`](../ExactSupportSolution.lean#L7) — Teorema exacto configurado para la verificación independiente con Comparator (exportación aceptada de la prueba).

### 2. Lema — representación con signo

[Página del artículo 2](../Article.en.pdf#page=2)

Para enteros no negativos $P,Q$, existe una representación con exactamente $P$ apariciones positivas y $Q$ negativas de matrices de permutación si y solo si existen matrices enteras no negativas $p,q$ con sumas constantes enteras de filas y columnas, respectivamente $P,Q$, y $p-q\equiv A\pmod3$. La longitud mínima de una lista con signo es $\beta(A)$.

[`signed_lift_iff`](../LowerBase22.lean#L549) · [`signed_to_field_support`](../LowerBase22.lean#L1877) — Levantamiento entero y conversión de listas con signo a soporte sobre el cuerpo (la conversión inversa está en el artículo).

### 3. Lema — redondeo por categorías

[Página del artículo 3](../Article.en.pdf#page=3)

Supongamos que $x_{ij}\in[0,1]$ son racionales, que sus sumas de filas y columnas son enteras y que cada celda pertenece a una de un número finito de categorías. Existe una matriz binaria $X$ con las mismas sumas de filas y columnas, de modo que cada subtotal de categoría en cada fila y columna es el suelo o el techo de su subtotal fraccionario. Una celda con $x_{ij}=0$ o $1$ conserva ese valor.

[`category_round`](../LowerBase22.lean#L853) — Declaración del export aceptado; no necesariamente un objetivo de verificación separado

### 4. Lema — suma común nula

[Página del artículo 4](../Article.en.pdf#page=5)

Si la suma común es cero, entonces $\beta(A)\le2\left\lceil 2n/3\right\rceil$.

[`zero_lift`](../ModOne.lean#L441) — Declaración del export aceptado; no necesariamente un objetivo de verificación separado

### 5. Lema — perfil exacto de reparación

[Página del artículo 4](../Article.en.pdf#page=5)

Las listas con signo de longitudes $P,Q$ existen si y solo si existen la selección descrita anteriormente y perfiles enteros no negativos de filas y columnas $U,V$, equilibrados cada uno por separado entre filas y columnas, que satisfacen


$$
d_\ell=t_\ell+V_\ell-U_\ell,\qquad
 y_\ell\le P-t_\ell-2U_\ell-V_\ell .\tag{1}
$$

[`exact_profile_iff_signed`](../LowerBase22.lean#L2107) — Fuente relacionada; no es una declaración del export aceptado

### 6. Lema — completado de filas repetidas

[Página del artículo 5](../Article.en.pdf#page=6)

Supongamos que $h>0$ filas comparten la misma palabra sin entradas nulas, igual a dos en un conjunto de columnas $C$ y a uno en su complemento. Fijemos perfiles de reparación enteros equilibrados con reparaciones nulas en esas $h$ filas. Supongamos que las filas marcadas (las demás) tienen selecciones fraccionarias que cumplen sus restricciones de fila, y sea $D_j$ el grado de selección restante de la columna tras restar sus contribuciones del grado requerido en (1). Si $0\le D_j\le h$, las selecciones marcadas junto con las cargas restantes de residuo dos respetan las cotas de columna, y


$$
\sum_{j\in C}D_j\le h(P-t_R),
$$


donde $t_R$ es el objetivo común de las filas repetidas, entonces existe una representación con signo con los presupuestos prescritos.

[`complete_scaled`](../UniformCompletion.lean#L113) — Completación escalada para suma común uno; el artículo enuncia la versión racional general.

### 7. Proposición — testigos de la cota inferior exacta

[Página del artículo 5](../Article.en.pdf#page=6)

Para todo $n\ge6$ existe una matriz semimágica con $\beta(A)\ge\left\lceil 4n/3\right\rceil$.

[`field_lower`](../LowerBase22.lean#L7547) · [`lower_all`](../LowerBase22.lean#L769) — Cota inferior sobre el cuerpo y testigos para listas con signo.

### 8. Lema — dos emparejamientos

[Página del artículo 7](../Article.en.pdf#page=8)

Supongamos $n\ge4$ y suma común uno. Existen permutaciones $\sigma,\tau$ tales que $W=P_\sigma+P_\tau$, como matriz entera, satisface $W_{ij}\le1$ en las celdas de residuo dos. Si $W_{ij}>0$ en una celda nula, tanto su fila como su columna contienen otro cero.

[`allowed_matching`](../LowerBase22.lean#L7117) · [`second_matching`](../ModOne.lean#L48) — Primer y segundo emparejamiento, respectivamente.

### 9. Proposición — cota superior en la clase de residuo uno

[Página del artículo 7](../Article.en.pdf#page=8)

Si $n=3m+1$ con $m\ge2$, entonces toda matriz semimágica $A$ satisface $\beta(A)\le4m+2$.

[`modOne_within`](../ModOne.lean#L468) · [`sharp_modOne`](../ModOne.lean#L503) — Cota superior completa con signo y resultado sobre el cuerpo.

### 10. Lema — orden 3m+2

[Página del artículo 8](../Article.en.pdf#page=9)

Para $m\ge2$, toda matriz semimágica de orden $3m+2$ admite una lista con signo de longitud a lo sumo $4m+3$.

[`sharp_modTwo`](../ModOne.lean#L512) · [`sharp_all`](../Final.lean#L773) — Cota completa sobre el cuerpo; conversión a listas con signo mediante el lema 2.

### 11. Lema — orden divisible por tres, suma común uno

[Página del artículo 9](../Article.en.pdf#page=10)

Para $m\ge2$, toda matriz de orden $3m$ cuya suma común sea uno admite una representación con signo de longitud a lo sumo $4m$.

[`global_sharp`](../ExactGlobal.lean#L62) · [`backward_one_complete`](../ExactGlobal.lean#L57) · [`signed_or_directional_all`](../SmallDirectional.lean#L95) — Resultado global completo, caso inverso final y reducción inicial; el lema 2 convierte la cota sobre el cuerpo en una lista con signo.

### 12. Corolario — cota de Myerson en todos los órdenes positivos

[Página del artículo 11](../Article.en.pdf#page=12)

Para todo entero positivo $n$ y toda matriz semimágica $A$ de orden $n$ sobre $\mathbb{F}_3$, se cumple $\beta(A)\le\left\lceil 3n/2\right\rceil$.

[`myerson_upper`](../LowerBase22.lean#L1922) — Fuente relacionada; no es una declaración del export aceptado

### 13. Obstrucción por líneas sin ceros

Sea $A$ una matriz de orden $n=3k+2$ sobre $\mathbb F_3$, con $k\ge2$ y suma común nula. Si en total a lo sumo cuatro filas y columnas no contienen ceros, entonces $\beta(A)\le4k+2$. En particular, si $\beta(A)=4k+3$, hacen falta al menos cinco de esas líneas.

[Enunciado en el artículo](../Article.en.pdf#page=12) · [Demostración clásica en el suplemento matemático](../Supplement.en.pdf#full-line-proof)

Este trabajo se realizó con ayuda sustancial de GPT-6.2.

### 14. Teorema — Filas mixtas de orden 3k+2

Sea $n=3k+2$, $k\ge2$. Las filas de $A$ son $a$ copias de $(1,\ldots,1,2)$, $b$ copias de $(2,\ldots,2,1)$ y $z$ filas nulas, con $a,b>0$, $a+b+z=n$ y $a\equiv b\pmod3$. Entonces $\beta(A)=4k+3$ si $z=0$ o $\max(a,b)>2k+1$, y $\beta(A)=4k+2$ en caso contrario. Las permutaciones de filas y columnas, la transposición y el cambio global de signo conservan la afirmación.

[Enunciado en el artículo inglés](../Article.en.pdf#page=12) · [Demostración clásica en el suplemento inglés](../Supplement.en.pdf#mixed-row-proof)

### 15. Teorema — Estabilidad inversa y distancia de Hamming por líneas

Sean $n=3k+1$, $k\ge2$, y $A$ la matriz formada por $(1,\ldots,1,0)$, $(2,\ldots,2,0)$ y $n-2$ filas nulas. Entonces $\beta(A)=4k$. Para toda matriz $B$ que alcanza el máximo exacto de orden $n$, con cualquier suma común, la distancia de Hamming máxima entre filas y columnas correspondientes satisface $d_{\mathrm{line}}(A,B)\ge\lceil(n-1)/2\rceil$.

[Enunciado en el artículo inglés](../Article.en.pdf#page=13) · [Demostración clásica en el suplemento inglés](../Supplement.en.pdf#inverse-line-proof)
