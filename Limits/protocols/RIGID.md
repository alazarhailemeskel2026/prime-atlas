# One optimal writer forces one reader

**Domain.** Binary source coding in the Hamming cube. An encoder $a:\{0,1\}^{14}\to\{0,1\}^4$ sends a four-bit message. A decoder $f:\{0,1\}^4\to\{0,1\}^{14}$ returns a whole word. A miss means more than four wrong bits. The source is uniform in the first theorem.

**Claim.** If $(a,f)$ and $(a,g)$ each miss exactly $688$ words out of $16\,384$, then $f=g$ on all sixteen messages, including their labeling. This claim uses the threshold criterion alone. The encoder may break ties arbitrarily, and may even choose a farther covered row.

The starting point is the equality condition for the covering problem in `OptMain.lean`, together with `Cube.Audit.misses_iff` in `AuditRules.lean`. Each reader has pairwise row distances seven or eight. Each writer must take a hit whenever a hit exists. Padding the words with an overall parity bit preserves the radius-four test. The extended tables $F,G$ therefore consist of even words of length fifteen, and all distinct row indices in either table have row distance eight. For even $y$, let $b(y)$ be the writer's answer after deleting the parity bit. A row within four of $y$ forces $b(y)$ to select some row within four in that same table.

## 1. Every changed row must move exactly two coordinates

Map bits to signs and prepend a constant $+1$ to each row. This gives a square sign matrix $H$ of order sixteen with $HH^\top=16I$. Thus $H^\top H=16I$, every nonconstant column is balanced and every two nonconstant columns realize each bit pair four times. In particular, for any word $z$,

$$
\sum_j d(z,G_j)=15\cdot 8=120.
$$

Fix $i$ with $F_i\ne G_i$. Since the distance between two even words is even, some $j\ne i$ has $D=d(F_i,G_j)\le 6$. An even word within two of a row forces its exact index, since the remaining rows are at least six away. If $D\le 4$, a midpoint or endpoint lies within two of both $F_i$ and $G_j$ and has even weight, forcing two distinct answers. Hence $D=6$.

Let $S$ consist of the six coordinates on which $F_i$ and $G_j$ differ. For every two-subset $A\subseteq S$, flip $A$ in $F_i$ to form $y$. This forces $b(y)=i$ and puts $y$ within four of $G_j$. Consequently $y$ is also within four of $G_i$. Since $G_i$ and $G_j$ have distance eight, their two sets of errors against $y$ have size four each and are disjoint. Thus $G_i$ agrees with $F_i$ on $S\setminus A$. Varying $A$ gives agreement on all of $S$. The other two disagreements of $G_i$ with $G_j$ are outside $S$, where $F_i$ and $G_j$ agree. This proves $d(F_i,G_i)=2$.

## 2. Counting the words lost by one moved row

Write $U$ for the two moved coordinates in row $i$. For $j\ne i$, write $D_j$ for the eight coordinates where $F_j$ differs from $F_i$. Put $r_j=|U\cap D_j|$. By the two-column count above, the numbers of other rows with $r_j=0,1,2$ are $3,8,4$ respectively. An unchanged $j$ must have $d(G_i,F_j)=8$, so $10-2r_j=8$. There are at most eight unchanged rows. Thus if any row changes, **at least eight rows change**.

To be within four of $F_i$ but farther than four from $G_i$, an even word must differ from $F_i$ on a four-set $A$ disjoint from $U$. This gives $\binom{13}{4}=715$ choices. Row $F_j$ also covers that word precisely when $A\subseteq D_j$. The total number of these other-row incidences is

$$
3\binom84+8\binom74+4\binom64=550.
$$

At least $715-550=165$ words are therefore uniquely covered by row $i$ in $F$ and missed by $G_i$. Their forced message is $i$, so the hit rule for $G$ makes all of them holes of $G$. These sets are disjoint for distinct $i$. Eight moved rows would require at least $8\cdot165=1\,320$ holes in $G$, exceeding its actual $688$. This proves the claim.

**Exact local count.** A pair $D_j,D_k$ intersects in four coordinates by the distance-eight condition. The four-set $D_j\cap D_k$ avoids $U$ for exactly

$$
\binom{15}{2}-2\binom82+\binom42=55
$$

pairs. This counts all pairs and subtracts those sharing one or both moved coordinates. No four centers can cover a word, since that would require four disjoint four-sets of errors within fifteen coordinates. Hence the exact number of forced losses per two-coordinate row change, before imposing global compatibility, is $715-550+55=220$. This exact refinement is unnecessary for the contradiction.

## 3. Public randomness when both parties also have private coins

Suppose the public seed is independent of the input. Conditional on that seed, the writer and reader may use independent private randomness. Their choices can be viewed as distributions on finite sets of deterministic functions. Randomness used only on the realized input or message can equivalently be sampled for every possible argument in advance.

If the worst input has miss probability at most $43/1024$, the uniform average over inputs both reaches the lower bound and cannot exceed it. Hence every input has probability exactly $43/1024$, and for every positive-probability public seed, all active deterministic writer-reader pairs conditional on it are optimal. Conditional independence makes every cross-pair active. Fix any active writer. By the claim, all active readers coincide. All active writers, in turn, must hit whenever that reader covers their input. For each input and public seed the miss indicator is therefore deterministic, regardless of either side's independent private coins.

For $M$ equally likely public outcomes, the number of misses per input is $43M/1024$. Coprimality implies $1024\mid M$. Thus **ten shared fair bits are necessary even with independent private randomness**, and `AuditFair.lean` supplies a matching construction. The divisibility argument concerns equally likely public outcomes. It does not determine the minimum support size or entropy for arbitrary unequal public weights. No claim of priority is made.

## Formal scope

[AuditRigid.lean](../lean/AuditRigid.lean) imports [AuditRules.lean](../lean/AuditRules.lean). Under `Cube.Audit`, `threshold_unique` proves the labeled decoder claim and `threshold_private` proves the constancy of the threshold error across the Cartesian product of active private choices. Their only reported axioms are `propext` and `Quot.sound`. The averaging argument over the private choices is given here in prose. The finite divisibility and matching construction with deterministic decisions given a common seed are in [AuditFair.lean](../lean/AuditFair.lean).

The formal count obtains the lower bound of 165 without the optional exact refinement to 220. In detail, for a moved row $i$, let $t_j=d(G_i,F_j)-7$. The established first and second moment identities give $\sum_j t_j=8$ and $\sum_j t_j^2=64$. Thus $\sum_j(t_j-1)^2=64$. Row $i$ contributes 36, every other changed row contributes at most four, and every unchanged row contributes zero, giving at least eight changes. The finite intersection routine computes the number $L_j$ of lost words of $i$ also covered by $F_j$. Its counts $715,15,35,70$ at distances $2,6,8,10$ satisfy

$$
8L_j=15t_j^2+80t_j+185+5560\mathbf 1_{\{j=i\}}.
$$

Summing gives $\sum_jL_j=1265$, including $L_i=715$. Thus at least $715-(1265-715)=165$ of the lost words must be assigned to $i$ and missed. The formal argument counts these assignments directly.
