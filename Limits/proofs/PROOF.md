# Sixteen forecasts leave at least 688 words uncovered

**Domain** · Binary covering codes of length 14 and Hamming radius four. This finite result applies to fourteen-site prime windows whenever the windows realize every binary pattern.

**Theorem.** For any sixteen binary words of length fourteen, at least **688** of the $2^{14}=16{,}384$ words have distance at least five from every listed word. Equality holds precisely when every pair of listed words has distance seven or eight. The minimum is therefore 688.

The numerical ingredient is a finite list of integer coefficients in [dual2.json](dual2.json). An exact [Python verifier](verify2.py) checks every required inequality with no optimization package. The coefficients arose from a linear program developed using a local counting argument and a quadratic inequality for the matrix of inner products of the centers.

## 1. Extend the words and count the excess

Append a parity bit to make each word even. This gives a bijection from fourteen-bit words to even fifteen-bit words, rounding distances up to the next even integer if necessary. Thus a radius-four ball still has the same members under this bijection.

Start with sixteen distinct even centers $C_1,\dots,C_{16}$. Write $H$ for the number of uncovered even words. The argument only needs the case $H\le688$. Each ball of even words at distances zero, two and four contains $1+105+1365=1471$ words. Write $m(y)$ for the number of balls covering the even word $y$. For $i\ne j$ put

$$
D_{ij}=\sum_{y\text{ covered by } i,j}\frac{2}{m(y)}.
$$

An even word with $m>0$ appears in $m(m-1)$ ordered pairs. Therefore

$$
\sum_i\sum_{j\ne i}D_{ij}
=2\sum_{y:m(y)>0}(m(y)-1)
=2(16\cdot1471-16384+H)=2(7152+H).
\tag{1}
$$

The goal is a lower bound of $16\cdot980=15680$ on this sum.

For distinct centers put $a_{ij}=\min(10,d(C_i,C_j))$. These types belong to $R=\{2,4,6,8,10\}$. Write $P_a$ for the size of the intersection of two balls with type $a$. For three centers $i,j,k$, write $T_{abc}$ for the size of the intersection of their balls where $a=a_{ij}$, $b=a_{ik}$ and $c=a_{jk}$. A type 10 makes either intersection empty by the triangle inequality. Otherwise the distances determine the three centers up to a common translation and permutation of coordinates. Translate $C_i$ to zero, give $C_j$ the first $a$ coordinates and give $C_k$ a set of $b$ coordinates with $(a+b-c)/2$ of them in the first $a$. Check the intersection among the 1,471 words of weight at most four and even. The pair sizes in the order of $R$ are

$$
(P_2,P_4,P_6,P_8,P_{10})=(756,426,210,70,0).
$$

## 2. Two necessary tests at each center

At a fixed center $i$ let $n_a$ count other centers of type $a$. These five counts are nonnegative and sum to fifteen. At least $5005-688=4317$ words on its shell of radius 6 must be covered. On the union of its shells of radii 8 and 10, at least $6435+3003-688=8750$ must be covered. A center at each exact distance can cover the following number on the two sets.

| Exact distance | 2 | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Shell 6 | 715 | 715 | 595 | 420 | 210 | 0 | 0 |
| Shell 8 or 10 | 0 | 330 | 666 | 946 | 1146 | 1221 | 1001 |

The checker counts by translating a ball. Alternatively the number of points at distance $r$ from the other center and $s$ from $i$ is $\binom d{(d+r-s)/2}\binom{15-d}{(r+s-d)/2}$ for separation $d$, with invalid binomial indices contributing zero. Sum over $r=0,2,4$ and the desired $s$.

Use the largest of the last three entries in each row for type 10. Counting with repetitions gives

$$
\begin{aligned}
715 n_2+715 n_4+595 n_6+420 n_8+210 n_{10}&\ge4317,\\
330 n_4+666 n_6+946 n_8+1221 n_{10}&\ge8750.
\end{aligned}
\tag{2}
$$

There are $\binom{19}4=3876$ five-tuples to check. Exactly 2,294 satisfy (2). Define
$$
q_a=(8-a)/2,\qquad g_i=\sum_a n_a q_a.
$$
The first row's coefficients are bounded by $420+210q_a$ and the second row's by $999-333q_a$. Consequently $-9\le g_i\le18$.

## 3. The quadratic inequality

Let $Q$ have diagonal zero and entries $q_{a_{ij}}$ elsewhere. Set $z_i=20-g_i$, so all $z_i$ are nonnegative. Represent each center by a sign vector of length fifteen. Their Gram matrix has diagonal 15 and entries $15-2d(C_i,C_j)$ off the diagonal. The matrix $16I-J+4Q$ dominates it entry by entry, where $J$ is the all-ones matrix. Applying both matrices to $z$ as quadratic forms and using the nonnegativity of a squared norm gives

$$
0\le 16\sum_i z_i^2-\left(\sum_i z_i\right)^2+4z^\top Qz
=16\sum_i g_i^2-\left(\sum_i g_i\right)^2+4z^\top Qz.
$$

In particular,

$$
\sum_i G_i\ge0,\qquad
G_i=4g_i^2+z_i\sum_{j\ne i}q_{a_{ij}}z_j.
\tag{3}
$$

This use of the clipped distances only requires the inequality on nonnegative vectors.

## 4. The finite certificate

Use $M=600000$. The certificate supplies four integers $B_a$ in each row indexed by $g=g_i$. They correspond to $a=2,4,6,8$. Set $B_{10}=0$. It also gives a table of integers $L_{ab,c}$ independent of $g$, symmetric in $a,b$. A null entry means the triangle inequality fails, which cannot happen for distances clipped at ten. For each feasible type triple the verifier checks

$$
L_{ab,c}+L_{ac,b}+L_{bc,a}=0.
\tag{4}
$$

For the present $g$ define the following integers.

$$
\begin{aligned}
A_a&=\min_{2\le t\le16}\left\lfloor
  \frac{P_a(2M+t(t-2)B_a)}t\right\rfloor,\\
K_c&=26000(20-g)(4-3q_c),\\
W_{ab}&=\min_{c}\left\{ L_{ab,c}-(B_a+B_b)T_{abc}-(q_a+q_b)K_c\right\}.
\end{aligned}
$$

In the last line take all $c\in R$ forming a triangle with $a,b$. The remaining finite check, performed for every tuple satisfying (2), is

$$
\sum_a n_a(A_a-q_aK_a)
+\sum_{a<b}n_an_bW_{ab}
+\sum_a\binom{n_a}{2}W_{aa}
-312000g^2\ \ge\ 980M.
\tag{5}
$$

The tuple $(0,0,0,15,0)$ gives equality. Every other tuple has an integer margin of at least 64,551, with the minimum at $(1,5,7,0,2)$. The two input tables and the exhaustive checks make this a finite integer inequality, independent of how the coefficients were found.

## 5. Why the certificate proves the bound

At a point of multiplicity $t$ shared by $i,j$, the definition of $A_a$ gives $2M/t\ge A_a/P_a-(t-2)B_a$. Summing over the intersection of their two balls gives

$$
M D_{ij}\ge A_a-B_a\sum_{k\ne i,j}T_{a_{ij},a_{ik},a_{jk}} .
$$

For $P_a=0$ both sides vanish. At the center $i$, sum over $j\ne i$ and add $L_{ab,c}$ once per unordered pair $j,k$ of other centers. The triple contribution on the right becomes $L_{ab,c}-(B_a+B_b)T_{abc}\ge W_{ab}+(q_a+q_b)K_c$. Inequality (5) then gives

$$
M\sum_{j\ne i}D_{ij}+\sum_{\{j,k\}}L_{ab,c}
\ \ge\ 980M+312000g_i^2
+\sum_a n_a q_aK_a+\sum_{\{j,k\}}(q_a+q_b)K_c .
\tag{6}
$$

To simplify the last two terms, fix $j\ne i$. The term $q_{a_{ij}}K_{a_{ij}}$ accounts for the neighbor $i$ of $j$. The other terms with this factor $q_{a_{ij}}$ run over its fourteen remaining neighbors $k$. Thus the last two sums combine to

$$
\sum_{j\ne i} q_{a_{ij}}\sum_{k\ne j}K_{a_{jk}}
=26000 z_i\sum_{j\ne i}q_{a_{ij}}(60-3g_j)
=78000 z_i\sum_{j\ne i}q_{a_{ij}}z_j .
$$

Here every $K$ uses the original row $g_i$. Therefore (6) has right side $980M+78000G_i$. Summing over $i$ cancels the $L$ terms by (4), and the $G_i$ terms have nonnegative sum by (3). Using (1) proves $2(7152+H)\ge16\cdot980$, or $H\ge688$. Whenever any pair has type other than eight, the strict margin in (5) makes the conclusion strict.

## 6. Equality and repeated guesses

When all pair distances equal eight, any word covered by at least two centers has distance exactly four to each, with the four differing coordinates disjoint for distinct centers. Thus it belongs to at most three balls. Every pair has intersection size 70 and every triple intersection size 1. Inclusion and exclusion gives

$$
H=16384-16\cdot1471+\binom{16}2\cdot70-\binom{16}3=688.
$$

Such centers exist. Use the fifteen nonzero vectors in $\mathbb F_2^4$ as coordinate labels. The row for $u\in\mathbb F_2^4$ contains the fifteen binary dot products with $u$. Every nonzero linear functional is one on exactly eight labels, so distinct rows differ in eight coordinates and each has even weight. Deleting one coordinate gives the fourteen-bit construction.

Repeated guesses can be replaced by new distinct guesses without losing any covered point. If initially at most 688 points were missed, at least one point must still be missed because a fully covered list would remain fully covered after padding. Choosing such a missed point for a duplicate strictly decreases the number missed and contradicts the distinct-case bound. Equality thus requires all sixteen guesses to have been distinct.

## 7. Meaning for prediction

For any sixteen forecasts there are at least 688 patterns causing five or more mistakes even if a sender sees the whole pattern and chooses the best forecast. When the sender and receiver share a uniform fourteen-bit word, the sender may XOR this word with the input, choose a nearest forecast, and transmit its four-bit index. The receiver undoes the XOR. The explicit table above then has probability $688/16384=43/1024$ of five or more mistakes for **every fixed input**. No shared-randomness strategy can have a smaller maximum failure probability, because for every fixed random seed the average failure probability over uniform inputs is at least this large. This statement concerns distributions over distinct words and worst-case inputs. It does not assert a frequency of these patterns among actual primes.

Run the certificate with Python 3.10 or later.

```powershell
python -B verify2.py
```

