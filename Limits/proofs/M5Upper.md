# Twenty-eight summaries suffice

**Domain** · Binary covering codes of length 14 and Hamming radius four.

For every fourteen-bit input at least one of these 14 words or its 14-bit complement gets ten or more bits right.

```text
1409  2818  5636  11272  6288  12576  8896
 174   348   569   1138  2149   4171  8215
```

These are ordinary decimal integers. Read their bits starting with the least significant one and include leading zeroes up to fourteen positions. Replace $x$ by $16383-x$ for its complement.

This is a previously known upper bound. [Kéri’s binary table, page 2](https://old.sztaki.hu/~keri/codes/2_tables.pdf#page=2) records $K_2(14,4)\le28$, credited in [the upper-bound key, entry s](https://old.sztaki.hu/~keri/codes/2_tables.pdf#page=5) to Hämäläinen, Honkala, Kaikkonen and Litsyn (1993). The construction here uses the order-14 circulant design in [Koukouvinos’s table, $m=7$](https://documents.uow.edu.au/~jennie/D-optimal/small.even.order.html) with the generator sets reindexed by $j\mapsto6-j$. This derivation does not require an identification of the exact code used in 1993.

## Why all inputs are covered

Write $+1$ for a zero bit and $-1$ for a one bit. Index rows and columns modulo seven. Define $U_{ij}=-1$ if $j-i=0$ and $+1$ otherwise. Define $V_{ij}=-1$ if $j-i\in\{0,1,3\}$ and $+1$ otherwise. The displayed words in order are the sign rows of

$$
A=\begin{pmatrix} U&V\\-V^\top&U^\top\end{pmatrix}.
$$

Two different rows of $U$ have inner product $3$. Two different rows of $V$ have inner product $-1$ because the six ordered differences of distinct elements of $\{0,1,3\}$ are exactly the six nonzero residues modulo seven. The same holds for their columns. All these circulant blocks commute, being polynomials in the cyclic shift. Thus, with $J$ the all-ones matrix of order seven,

$$
A^\top A=\operatorname{diag}(12I+2J,12I+2J).
$$

For a sign input $y=(u,v)$ split into halves of length seven, both coordinate sums are odd. Hence

$$
\|Ay\|^2=12\cdot14+2\left(\sum_i u_i\right)^2+
2\left(\sum_i v_i\right)^2\ge172.
$$

The correlation between $y$ and a row at Hamming distance $d$ is $14-2d$. If neither a row nor its complement is within four, then $5\le d\le9$. The first seven rows have weight four and the last seven weight five. Thus exactly seven distances are even and seven odd. At even distances in that range the absolute correlation is at most $2$, and at odd distances it is at most $4$. That would give $\|Ay\|^2\le7(2^2+4^2)=140$, a contradiction.

## What the computer checks

At nearest distance $0,1,2,3,4$ the respective counts are $28,392,2548,8652,4764$. These sum to $16\,384$. One can send a single five-bit index, leaving four unused possibilities. If both ends agree on a batch length $B$, the base-28 integer formed by $B$ indices needs at most $\lceil B\log_2 28\rceil$ bits. For $31$ rows that is $150$ bits.

`M5UpperList.lean` proves `Cube.UpperList.upper28` directly from the words. Its general lemma `Cube.UpperList.certify` treats a ball as one Boolean per target and takes the bitwise union across the list. For these 28 words Lean verifies the result is exactly $2^{16384}-1$, a one in every position. The theorem verifies coverage. The finer counts can be checked with the short Python code below.

```python
A = [1409, 2818, 5636, 11272, 6288, 12576, 8896,
     174, 348, 569, 1138, 2149, 4171, 8215]
L = A + [16383 - a for a in A]
hist = [0] * 15
for x in range(16384):
    d = min((x ^ a).bit_count() for a in L)
    hist[d] += 1
assert hist == [28, 392, 2548, 8652, 4764] + [0] * 10
```
