# Seventeen guesses miss at least 128 patterns

**Domain** · Binary covering codes of length 14 and Hamming radius 4.

**Theorem.** Among the 16,384 binary words of length fourteen, at least **128** have distance greater than four from every word in any list of seventeen guesses. Thus

$$
K_2(14,4)\ge18,\qquad
\frac{\text{words covered}}{16384}\le\frac{127}{128}.
$$

The argument is a finite, computer-assisted proof. Its inputs are a [table of integers](cert128.json) and the [verification program](check128.cjs). To repeat the calculation, place these files together and run **node check128.cjs** with Node.js. The program uses only built-in modules. A numerical linear program suggested the table. Verification is exact and needs no solver.

The bound need not be sharp. Any application to prime windows requires a separate proof that all fourteen-bit words occur. Even then, counting distinct words does not determine how often those words appear among primes.

## 1. Count repeated coverage

Replace repeated guesses, if necessary, by additional distinct words. Doing so can only increase coverage. Append a parity bit to each word. This identifies the domain with the even words of length fifteen. A distance $d$ becomes $2\lceil d/2\rceil$, preserving the test for distance at most four. Translation by an even word and coordinate permutations preserve the domain and distances.

Write $\mathcal B_i$ for the radius-four ball about center $i$. Each contains $1+105+1365=1471$ even words. Let $m_x$ count the balls containing $x$, and let $H$ count uncovered words. For each ordered pair $i\ne j$, put

$$
D_{ij}=\sum_{x\in \mathcal B_i\cap \mathcal B_j}\frac{2}{m_x}.
$$

A covered point contributes $2(m_x-1)$ over its $m_x(m_x-1)$ ordered pairs. Assume for a contradiction that $H\le127$. Then

$$
\sum_{i\ne j}D_{ij}=2(17\cdot1471-16384+H)\le17500. \tag{1}
$$

We will force a strictly larger total. Two useful facts drive the proof. Four centers at distance eight from the same center must have an overlapping pair on its eighth shell. And the sum of overlaps with any one neighbor on the sixth shell is bounded by the entire repeated coverage of that shell.

## 2. Count intersections

Fix a center $i$ and translate it to zero. Use $d_{ij}$ for actual distance and $a_{ij}=\min(d_{ij},10)$ for its type. The types, in table order, are $2,4,6,8,10$. Write $v_d$ for the number of other centers at distance $d$ from $i$, and $n_a$ for their counts by type. Both lists sum to sixteen. The last entry of $n$ is $v_{10}+v_{12}+v_{14}$.

The number of weight-$r$ targets covered by a center of weight $d$ is

$$
C_{dr}=\sum_{t:\ r+d-2t\le4}\binom dt\binom{15-d}{r-t},
$$

since $t$ counts common ones. Impossible binomial coefficients are zero.

| $d$ | $r=6$ | $8$ | $10$ | $12$ | $14$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 715 | 0 | 0 | 0 | 0 |
| 4 | 715 | 330 | 0 | 0 | 0 |
| 6 | 595 | 540 | 126 | 0 | 0 |
| 8 | 420 | 645 | 301 | 35 | 0 |
| 10 | 210 | 645 | 501 | 110 | 5 |
| 12 | 0 | 495 | 726 | 235 | 15 |
| 14 | 0 | 0 | 1001 | 455 | 15 |

The pair intersection $P_a=|\mathcal B_i\cap \mathcal B_j|$ is $756,426,210,70,0$ in type order, by summing the analogous columns $r=0,2,4$.

For actual distances $u,v,w$ of $ij,ik,jk$, respectively, put $s=(u+v+w)/2$. In each coordinate the three centers agree or one is exceptional. The four counts, in order of agreement and then exceptions $i,j,k$, are $15-s,s-w,s-v,s-u$. Nonnegativity is necessary and sufficient for feasibility. To realize them, take each indicated coordinate pattern and translate the first center to zero. The other two then have even weights $u,v$.

In the polynomial

$$
(1+XYZ)^{15-s}(X+YZ)^{s-w}(Y+XZ)^{s-v}(Z+XY)^{s-u},
$$

each factor records both target bits, with exponents equal to distances from the three centers. Sum coefficients whose $Y,Z$ exponents belong to $\{0,2,4\}$. Requiring the $X$ exponent to equal $r$ gives $F_r(u,v,w)$, the common coverage by $j,k$ in the $r$-shell about $i$. Allowing $X$ exponents $0,2,4$ gives the triple intersection.

Let $a,b,c$ be the corresponding clipped types. Clipping preserves the triangle inequalities and can only lower the perimeter, so the clipped triple is feasible. If any distance is clipped, the triple intersection vanishes both before and after clipping. Write $T_{abc}$ for this well-defined triple count. For the sixth shell use the conservative value

$$
F_{abc}=\min F_6(u,v,w),
$$

over all feasible actual distances with types $a,b,c$. The verifier checks every one of the 182 ordered feasible actual triples and uses 58 clipped triples up to exchanging $a,b$.

## 3. Constrain each distance profile

**Disjoint shells.** Every actual profile satisfies

$$
\sum_{r\in\{6,8,10,12,14\}}
\left(\binom{15}r-\sum_d v_dC_{dr}\right)_+\le127. \tag{2}
$$

Here $x_+=\max(x,0)$. Each summand gives a lower bound on misses in a separate shell.

**The eighth shell.** Join two weight-eight centers when their distance is at most eight. There cannot be four pairwise nonadjacent vertices. Indeed, six distances of at least ten have sum at least sixty. A coordinate with $t$ ones contributes $t(4-t)\le4$ to the sum, so all fifteen coordinates would require $t=2$. This gives only thirty ones, whereas the four centers have thirty-two.

There are therefore at most three connected components, since one vertex from each component forms an independent set. A spanning forest has at least $(n_8-3)_+$ edges. Along such edges the shell-eight overlap counts $F_8(8,8,w)$ for $w=2,4,6,8$ are $330,195,99,36$. Each edge therefore accounts for at least 36 repeated hits. This subtraction is valid simultaneously over the forest. If a shell target is covered by $m\ge1$ of these centers, the forest induced on them has at most $m-1$ edges. Hence a second necessary condition is

$$
330n_4+540n_6+645(n_8+n_{10})-36(n_8-3)_+\ge6435-127. \tag{3}
$$

Clipping overestimates the capacity of centers at distance twelve or fourteen, which is safe here.

**The sixth shell.** Define

$$
R_6=715(n_2+n_4)+595n_6+420n_8+210n_{10}-5005+127.
$$

At least $5005-127$ distinct targets in this shell are covered, while the table bounds total hits with multiplicity. Thus $R_6$ bounds the shell's repeated coverage $\sum_x(m_x-1)_+$. For any fixed $j\ne i$, the sum of overlaps of $j$ with all other neighbors counts $m_x-1$ at each shell target covered by $j$. Therefore

$$
\sum_{k\notin\{i,j\}} F_{abc}\le R_6. \tag{4}
$$

Each inequality in (4) holds separately, so each may receive its own nonnegative multiplier.

## 4. A global distance constraint from a single profile

Set $q_a=4-a/2$, $g_i=\sum_{j\ne i}q_{a_{ij}}$ and $S=\sum_{j<k}q_{a_{jk}}$. For each actual profile at $i$, the translated centers contain $N=\sum_d d v_d$ ones. A column with $t$ ones contributes $t(17-t)$ to the sum of all unordered distances. Let $D(N)$ be the largest sum of fifteen such contributions over column counts $0\le t\le16$ totaling $N$. Ignoring row constraints gives an upper bound, computed by the recurrence

$$
D_{\ell}(N)=\max_{0\le t\le16}\{D_{\ell-1}(N-t)+t(17-t)\},\qquad D=D_{15},
$$

starting at $D_0(0)=0$ and assigning $-\infty$ to impossible arguments. Clipping distances contributes at least $v_{12}+2v_{14}$ to $S$ beyond its unclipped value, from the pairs incident to $i$ alone. Consequently

$$
S\ge E(n):=\min_v\left(4\binom{17}2-\frac{D(N)}2+v_{12}+2v_{14}\right). \tag{5}
$$

The minimum uses every actual profile $v$ yielding $n$ and satisfying (2) and (3). A profile with no such lift is discarded. For later use,

$$
S=g_i+\sum_{\substack{j<k\\ j,k\ne i}}q_c .
$$

## 5. A nonnegative quadratic expression

Put $h_i=22-g_i$. Across all retained profiles the verifier finds $-8\le g_i\le19$. Write $w_i$ for the vector of fifteen signs of center $i$. Since $4q_{a_{ij}}=1+w_i\cdot w_j+2(d_{ij}-10)_+$, expanding gives

$$
\begin{aligned}
Q={}&\sum_{i\ne j}h_i h_j q_{a_{ij}}+
4\sum_i h_i^2-165\sum_i h_i+27225\\
={}&\frac14\left(\sum_i h_i-330\right)^2
+\frac14\left\|\sum_i h_i w_i\right\|^2
+\frac12\sum_{i\ne j}h_i h_j(d_{ij}-10)_+\ge0.
\end{aligned} \tag{6}
$$

The last term is nonnegative because all $h_i$ are positive. This argument uses the actual sign vectors before clipping.

## 6. Combine the inequalities

Use $M=15488000$ and $\lambda=1616000$. At a fixed $i$, read $B_a,U_a,J$ from rows of the certificate indexed by $g_i$, appending $B_{10}=0$. All $U_a$ and $J$ are nonnegative. Define

$$
A_a=\left\lfloor\min_{2\le m\le17}P_a
\left(\frac{2M}{m}+(m-2)B_a\right)\right\rfloor .
$$

For $P_a>0$, apply $A_a/P_a\le 2M/m+(m-2)B_a$ at $m=m_x$ for each point in $\mathcal B_i\cap\mathcal B_j$. The sum of $m_x-2$ counts all triple intersections with this pair. Thus

$$
M D_{ij}\ge A_a-B_a\sum_{k\notin\{i,j\}}T_{abc}. \tag{7}
$$

Both sides vanish for $P_a=0$. The coefficients can depend on $i$ because (7) is applied to ordered pairs.

The certificate supplies numbers $L_{ab,c}$ symmetric in $a,b$. For every feasible triangle the verifier checks $L_{ab,c}+L_{ac,b}+L_{bc,a}=0$. Adding $L_{ab,c}$ at center $i$ for its unordered pair of neighbors $j,k$ therefore makes zero net change over all centers.

Starting from the right side of (7) summed over all ordered pairs, apply these zero-sum additions and subtract the following nonnegative terms.

* Subtract $\lambda Q$ from (6).
* At each center subtract $J(S-E(n))$ from (5).
* At each ordered pair subtract $U_a(R_6-\sum_k F_{abc})$ from (4), where $k$ excludes $i,j$.

To distribute the quadratic term, note that $h_j=\sum_{k\ne j}(22-16q_{a_{jk}})/16$, since $j$ has sixteen neighbors. For fixed $i$ set $K_c=\lambda h_i(22-16q_c)/16$. In the expansion of $\lambda h_i\sum_{j\ne i}q_a h_j$, terms with $k=i$ give $q_aK_a$. The remaining terms give $(q_a+q_b)K_c$ per unordered neighbor pair.

Group the resulting terms and minimize separately over feasible $c$ for each neighbor pair. This can only weaken a lower bound. Define

$$
\begin{aligned}
W_{ab}=\min_c\big\{&L_{ab,c}-(B_a+B_b)T_{abc}
-(q_a+q_b)K_c\\
&-Jq_c+(U_a+U_b)F_{abc}\big\},\\
V_i={}&J(E(n)-g_i)+\sum_{j\ne i}(A_a-q_aK_a-U_aR_6)\\
&+\sum_{\substack{j<k\\j,k\ne i}}W_{ab}
-\lambda\left(4h_i^2-165h_i+\frac{27225}{17}\right).
\end{aligned}
$$

By construction $\sum_i V_i\le M\sum_{i\ne j}D_{ij}$.

## 7. Exact check and conclusion

The verifier enumerates all $\binom{22}{6}=74613$ actual profiles by splitting the last entry of each of the $\binom{20}{4}=4845$ clipped profiles. Conditions (2) and (3) retain 23,813 actual profiles giving 2,426 clipped profiles. For each retained clipped profile it sums sixteen individual terms and 120 unordered neighbor terms. Multiplication by seventeen clears the last denominator.

The smallest value of $17V_i-17500M$ is **19,474,480**, attained at the profile $(0,0,14,0,2)$ in type order. The calculation uses exact integers throughout. In particular

$$
17500M<\sum_i V_i\le M\sum_{i\ne j}D_{ij}\le17500M,
$$

contradicting (1). Thus $H\ge128$.

**Randomized guesses.** For any probability distribution over lists of seventeen guesses, the mean miss probability over uniform words is at least $128/16384=1/128$. At least one word therefore has miss probability at least $1/128$. For a fixed list, applying a common uniformly random XOR translation to its guesses gives the same miss probability $H/16384$ at every word, because translation preserves distance. No distribution of prime frequencies enters these statements.
