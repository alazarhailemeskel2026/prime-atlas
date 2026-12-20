# The exact mean error of a four-bit forecast

**Domain** · Hamming distance on fourteen-bit words, deterministic encoding with sixteen possible messages, and randomized encoding with a seed shared independently of the input.

**Theorem.** A sender sees the whole input $x\in\{0,1\}^{14}$ and sends four bits. The receiver outputs one of sixteen predetermined fourteen-bit forecasts. Over all 16,384 distinct inputs, the smallest possible sum of errors is **56,768**. Equivalently, the minimum uniform mean is
$$
\frac{56768}{16384}=\frac{887}{256}=3.46484375.
$$

A forecast table attains the minimum exactly when appending the even parity bit to each row makes every two different rows have distance eight. The sender must choose a nearest row, with ties free. Every other table incurs at least 56,772 errors even with its best sender. With shared randomness, the smallest possible **worst-input expected** error is also $887/256$.

The finite [prime-window family](../anchors.txt) has a witness for every input. The uniform mean above weights each distinct pattern once. Natural frequencies among primes may differ. The sender in this problem has already observed the target flags.

## 1. Count the errors by thresholds

Write $D(x)$ for the minimum distance to any forecast and put
$$
H_r=\#\{x:D(x)>r\}.
$$
The integer $D(x)$ counts the thresholds $r=0,\ldots,13$ that it exceeds. Consequently
$$
\sum_x D(x)=\sum_{r=0}^{13}H_r.
$$
A radius-$r$ ball contains $V_r=\sum_{j=0}^r\binom{14}{j}$ words. Counting all sixteen balls, even when some coincide, gives the following first four lower bounds.

| Radius $r$ | $V_r$ | $H_r\ge 16384-16V_r$ |
|---:|---:|---:|
| 0 | 1 | 16,368 |
| 1 | 15 | 16,144 |
| 2 | 106 | 14,688 |
| 3 | 470 | 8,864 |
| **Sum** | **592** | **56,064** |

We use one input from the [companion covering theorem](PROOF.md). Every table satisfies $H_4\ge688$, including tables with repeated rows. The short argument below supplies the rest of the optimization. The [integer verifier](verify2.py) and [certificate](dual2.json) support the finite part of that theorem.

## 2. One close pair suffices

Suppose two different indices have forecasts at distance $e\le6$. This includes $e=0$. The intersection of their radius-three balls has size
$$
J(e)=\sum_{i=0}^{e}\binom{e}{i}
        \sum_{j=0}^{3-\max(i,e-i)}\binom{14-e}{j}.
$$
An inner sum with negative upper limit vanishes. A point in the intersection differs from the first center in $i$ of the $e$ coordinates on which the centers differ and in $j$ of the other coordinates. Its distances to the centers are $i+j$ and $e-i+j$.

| $e$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $J(e)$ | 470 | 184 | 184 | 74 | 74 | 20 | 20 |

Every point counted in this intersection was counted at least twice in the volume bound. Thus $H_3\ge8864+20$. The other volume bounds and $H_4\ge688$ give
$$
\sum_x D(x)\ge56064+20+688=56772.
$$
The smallest overlap of two such balls already costs twenty errors. The minimizing table will spend just sixteen errors on thresholds above four.

## 3. Separation forces equality of all extended distances

Otherwise every pair of forecasts differs in at least seven positions. Append to each forecast the bit making its weight even. Distances round up to even integers, so the extended distances are all at least eight.

A coordinate with $k$ ones contributes $k(16-k)\le64$ to the sum of unordered pair distances. The fifteen coordinates therefore contribute at most $15\cdot64=960$. The 120 pairs require at least $120\cdot8=960$. Equality forces every pair distance to be eight and every coordinate to have eight ones.

An explicit construction labels the fifteen coordinates by the nonzero vectors of $\mathbb F_2^4$. The row indexed by $u\in\mathbb F_2^4$ has bit $u\cdot v$ at coordinate $v$. Every nonzero linear functional takes value one on eight vectors, so the rows are even and two different rows differ in eight coordinates. Remove any coordinate to get the fourteen-bit table. The parity extension restores the removed coordinate.

## 4. Every equidistant extension has the same histogram

Write $C_i$ for the extended centers. At radii zero through three the original spheres have disjoint balls for different centers, since the original pair distances are seven or eight. The first four volume bounds are exact.

**Radius four.** Parity extension preserves the test for distance at most four. In the even half of the fifteen-dimensional cube each ball has $1+\binom{15}{2}+\binom{15}{4}=1471$ points. A point common to two balls differs from each center in exactly four positions. Those two sets of differences are disjoint because the centers are eight apart. Thus a pair has $\binom84=70$ common points. A triple has exactly one, its coordinatewise majority. Indeed, the three majority difference sets are disjoint and their pairwise sizes sum to eight, forcing each size to be four. Four disjoint sets of four positions cannot fit into fifteen, so no point belongs to four balls. Inclusion and exclusion gives
$$
H_4=16384-16\cdot1471+\binom{16}{2}70-\binom{16}{3}=688.
$$

**Higher radii.** For any fifteen-bit word $y$, let $d_i$ be its distance to $C_i$. Each column is balanced, hence $\sum_i d_i=120$. In fact
$$
\sum_i(d_i-7)=8,\qquad \sum_i(d_i-7)^2=64. \tag{1}
$$
To see the second identity, replace binary digits by signs $(-1)^b$ and adjoin a column of ones. The resulting square matrix $A$ has mutually orthogonal rows of squared length 16, hence $A^\top A=16I$. Form a vector $v$ by adjoining $-1$ to the signs of $y$ at that same coordinate. The entries of $Av$ are $14-2d_i$, and $\|Av\|^2=16\|v\|^2=256$. This proves (1).

If an original target had nearest distance at least seven, its even extension would have all $d_i\ge8$, contradicting $\sum d_i=120$. Thus $D(x)\le6$ for every target.

Now suppose $D(x)\ge6$. Extend $x$ by the bit making its weight **odd**. Then all $d_i$ are odd and at least seven. The sixteen nonnegative numbers $d_i-7$ sum to eight and their squares sum to $8^2$. All cross products must vanish. Exactly one $d_i$ therefore equals fifteen, so $x$ is the bitwise complement of an original forecast. Conversely such a complement is at least six from every original forecast because the original pair distances are at most eight. The sixteen complements are distinct. They are exactly the targets with $D(x)=6$.

The resulting histogram is independent of the choice of equidistant extension.

| Minimum errors | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Number of inputs | 16 | 224 | 1,456 | 5,824 | 8,176 | 672 | 16 |

Thus $H_5=16$ and $H_r=0$ for $r\ge6$. The total is
$$
56064+688+16=56768.
$$
This beats the lower bound for every table having a close pair, which proves the theorem and its equality characterization.

## 5. A single randomized strategy attains both guarantees

Let $s$ be a shared uniform fourteen-bit word. The sender finds a nearest row to $x\oplus s$ and sends its index. The receiver takes that row and reverses the shift by applying $\oplus s$. For fixed $x$, the shifted word is uniform. Hamming distance is unchanged after reversing the shift. Thus **every fixed input** gets exactly the distribution in the table, divided by 16,384.

In particular, the expected error count is $887/256$, while the probability of five or more errors is $688/16384=43/1024$. More generally, for any nonnegative weights $p,q$, if $E$ denotes the realized error count, the smallest worst-input expected loss is
$$
\min_{\text{strategies}}\ \max_x\
\mathbb E\!\left[pE+q\mathbf1_{\{E\ge5\}}\mid x\right]
=
p\,\frac{887}{256}+q\,\frac{43}{1024}.
$$
For each fixed seed, the sum of errors over all inputs is at least 56,768 and the number of inputs with at least five errors is at least 688. This remains true if the sender sometimes chooses a non-nearest row. Average the weighted inequality over the independent seed, then take an input whose expected loss is at least the uniform average. This proves the lower bound. The translated strategy above attains it for all $p,q$ simultaneously.

The input proving the lower bound for an arbitrary competitor may depend on the weights. The attaining strategy uses the same nearest rule for both criteria.

## 6. What changes when the worst case matters?

The optimal uniform mean allows sixteen inputs with six errors. A different construction (see the separate study of the five-error constraint) limits every input to five errors and has total 57,200. That is 432 additional errors over the full cube in exchange for removing the six-error outcomes. The comparison concerns the displayed construction. The minimum under a hard limit of five requires a separate argument.

## Formal checks

The companion Lean modules use the standard library. The proof of (1) in `OptTail.lean` uses pair intersections to show that the sum over all targets of each squared deviation is zero. This avoids matrix inversion. The full histogram is in `OptHistogram.lean`. Theorems `Cube.Optimal.mean_optimal` and `Cube.Optimal.mean_gap` in `OptMean.lean` take the universal 688 bound as their sole covering assumption. `OptMeanCoins.lean` proves the weighted minimax inequalities for integer loss weights and finite nonnegative integer seed weights. Cross multiplication includes finite rational laws with positive total weight. The averaging proof above also covers arbitrary real mixtures of the finitely many deterministic rules.
