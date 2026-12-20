# The seventeen-center Lean proof

**Domain** · Binary covering codes of length 14 and Hamming radius 4.

In Lean 4.24, module `S128Main` proves that **every list of at most 17 guesses misses at least 128 words**. This gives $K_2(14,4)\ge18$. A list may be empty or contain duplicates. The result is a lower bound on the number of misses. It does not establish that 128 can be attained.

All three theorems below are in `Cube.S17.Adv`.

| Theorem | Statement in words |
|---|---|
| `holes128` | Seventeen distinct even words of length 15 miss at least 128 even words. |
| `uncovered14` | Every list of at most 17 words of length 14 has at least 128 misses. |
| `covering14` | Any list covering all words of length 14 at distance at most four has length at least 18. |

The underlying type `Cube.W n` consists of exactly $n$ bits. The quantity `Cube.S17.listHoles L` is the sum over all words $x$ of the indicator that every $y$ in $L$ satisfies $d(x,y)\ge5$. Module `S17Pad` handles duplicates, short lists, and parity extension. Its `listTransfer` theorem applies to any lower bound on misses for distinct even words.

## Randomized lists

`S128Random` imports `S128Main` and adds two results. Theorem `weightedMiss` treats any finite rational law represented by nonnegative integer weights on binary seeds. The total weight may be normalized whenever it is positive. There is a single input word on which the law misses with probability at least $1/128$. The input may depend on the law. Theorem `equalized` shows that applying one common uniformly random XOR shift to a fixed list gives miss probability $H/16384$ at every input, where $H$ is that list's number of misses.

These statements are about the full binary cube. Applying them to a family of prime windows requires a separate realization result. Counts of words give no information by themselves about the frequencies of those windows.

## How the formal proof differs from the integer verifier

The mathematical argument in `ONE28.md` and its independent integer verifier use all seven actual distances. Lean uses the same charging inequalities and verifies a sufficient system on **five** counts. It never assumes a list of feasible profiles supplied by a separate program.

Write $(a,b,c,d,e)$ for the counts of clipped distances $2,4,6,8,10$ at one center. They are nonnegative integers totaling 16. The last class includes actual distances 10, 12, and 14. Write $u$ and $v$ for the actual counts of distances 12 and 14. Assume at most 127 holes, and define

$$
\begin{aligned}
g&=3a+2b+c-e,\\
x&=330b+540c+645d+645e-6308,\\
y&=126c+301d+1001e-2876,\\
z&=9311-330b-666c-946d-1146e.
\end{aligned}
$$

### Shell tests

`S128Radial` obtains the following inequalities from the capacities on shells 8 and 10 and on their union.

$$
150u+645v\le x,\qquad 275u\le y,\qquad z\le75u.
$$

For the union, distances 10, 12, and 14 contribute 1146, 1221, and 1001 respectively. Bounding the last value by 1146 leaves the correction $75u$. The union counts the allowance of 127 holes only once.

Combining these with the separate tests on shells 6 and 12 and the overlap test on shell 8 gives the seven conditions in `Cube.S17.Adv.admitted` from module `S128Guard`.

$$
\begin{aligned}
715a+715b+595c+420d+210e &\ge4878,\\
35d+455e&\ge328,\\
x&\ge0,\qquad y\ge0,\\
z&\le75\lfloor x/150\rfloor,\qquad z\le75\lfloor y/275\rfloor,\\
x&\ge36(d-3).
\end{aligned}
$$

For the last test, `S128Roots` orders the centers. An eighth-shell center is a root if it has no earlier eighth-shell neighbor at distance at most 8. Distinct roots are at distance at least 10. Give coefficient 1 to the original center, 2 to each root and 0 to all other centers in the quadratic form of the sign vectors. With $r\ge4$ roots the center contributes $15-2r\le7$, and each root contributes at most $78-20r\le-2$. The form would be negative, so $r\le3$.

`S128Eight` counts a hit as repeated whenever an earlier center hits the same target. Each nonroot contributes at least 36 repeated hits by the verified pair overlap on shell 8. The first hit of each covered target remains uncharged. This proves the stated overlap deduction directly.

### Global bound without dynamic programming

Set $p=u+2v$. Since $u+v\le e$ and $150u+645v\le x$,

$$
0\le p\le P_*=\min\left(2e,\left\lfloor x/150\right\rfloor,
  \left\lfloor (x+345e)/495\right\rfloor\right).
$$

Let $S$ be the unordered sum of clipped scores $q$ across all pairs. Translate the selected center to zero. The total number of ones is $N=128-2g+2p$. In each column, $t$ ones contribute $t(17-t)$ to the sum of unordered distances. For any integer $r$,

$$
t(17-t)\le (16-2r)t+r(r+1),
$$

because $(t-r)(t-r-1)\ge0$ for integral $t$. Clipping increases $S$ by at least $p$ from pairs incident to this center. Summing over fifteen columns gives the bound proved in `S128Energy`,

$$
S\ge544-(8-r)N-\frac{15r(r+1)}{2}+p.
$$

Use $r=6,7,8,9$ and average the bounds for $r=7,8$. Then `S128EnergyRead` gives

$$
S\ge E_*=\max\left(-3-2g,\ 4,\ g,\ 2g-4-P_*,\ 4g-27-3P_*\right).
$$

This proof needs no enumeration of the hidden split of $e$.

### Comparison of the finite checks

| Check | Seven-distance verifier | Lean formulation |
|---|---:|---:|
| Initial profiles | 74,613 | 4,845 |
| Actual profiles surviving shell tests | 23,813 | No split required |
| Clipped profiles tested after filtering | 2,426 | 2,439 |
| Range of $g$ | $[-8,19]$ | $[-8,19]$ |
| Minimum margin in the paper's units | 19,474,480 | 19,474,480 |
| Minimizing profile | $(0,0,14,0,2)$ | $(0,0,14,0,2)$ |

The counts and minimum in this comparison are from separate exact enumeration. On the 2,426 common profiles the formula $E_*$ agreed with the verifier's minimum over all admissible splits. The Lean proof only needs a valid lower bound and strict positivity of each checked margin. The thirteen additional profiles are harmless because they also pass.

## Integer arithmetic and trust

`S128CertData` contains the witness coefficients. `S128CertTables` proves all chord and triangle inequalities, cyclic cancellation, symmetry and sign conditions needed for those coefficients. The proof only requires valid inequalities. It does not require any particular optimization method or a guarantee that the coefficients are optimal.

`S128CertProfile` checks the finite profiles using natural numbers. `S128CertPoly` and `S128Cert` prove the conversion back to signed arithmetic, including the offset $4{,}000{,}000{,}000\cdot16^2$ and all integer divisions. Ordered neighbor pairs double the paper's local score. With $M=15{,}488{,}000$, the kernel proves `scoreRow` is strictly greater than $2\cdot17500M$ on every admitted profile. The charge uses a separate exact scale $12{,}252{,}240$, divisible by each possible positive multiplicity from 1 to 17.

`S128Overlap` and `S128Six` verify the sixth-shell corrections. `S128Gram` and `S128GramExpand` give the quadratic correction. `S128Price` and `S128Read` combine the local inequalities. `S128Bridge` sums them and contradicts the assumption of at most 127 holes.

The five final theorems in `S128Main` and `S128Random` each report exactly `[propext, Quot.sound]` under `#print axioms`. The numerical checks use kernel reduction. Replaying them requires no solver, JSON parser, external oracle or native decision procedure. The earlier 57-hole proof in `S17Main` is independent of the final numerical certificate and is unnecessary for the 128-hole conclusion.
