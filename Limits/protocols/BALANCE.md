# Joint optimality determines the whole error distribution

**Domain.** Binary one-way coding with fourteen input bits, four transmitted bits, and a decoder returning a fourteen-bit word. The public randomness can have arbitrary probabilities and is independent of the input. Independent private choices are allowed.

Suppose that for **every** input $x$ the number $D$ of wrong output bits satisfies both

$$
\mathbb E[D\mid x]\le\frac{887}{256},
\qquad
\Pr(D\ge5\mid x)\le\frac{43}{1024}.
$$

Then every inequality is tight and each input has exactly this distribution.

| Number of errors | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Probability in units of $1/1024$ | 1 | 14 | 91 | 364 | 511 | 42 | 1 |

In particular the chance of a **perfect** reconstruction is always $1/1024$. The same probability holds for six errors, the largest possible loss in an optimal protocol.

Every public outcome has probability at most $1/1024$. Thus there must be at least 1,024 public outcomes. The public min-entropy and, for a discrete public source, Shannon entropy are both at least ten bits. Ten shared fair bits attain the bound. If there are exactly 1,024 choices or exactly ten bits of Shannon entropy, the choices are equiprobable and the sixteen reconstructions per choice partition the entire cube. The necessity of these conditions holds even if the choices use different nonlinear lists of reconstructions.

## A short proof

The [deterministic lower bounds](REVIEW.md) show that the uniform input average of each loss reaches the corresponding displayed bound. An average of numbers bounded above by a constant can equal that constant only if each number reaches it. Every input therefore attains both bounds. The same averaging in the other direction shows that each active deterministic pair of functions achieves its two minima on uniform inputs.

Consequently the reader table $C$ of an active pair has sixteen words whose distinct pair distances are seven or eight, and the writer always selects a nearest row. Write $c(x)=\mathbf1_{\{x\in C\}}$, $d(x)=\min_{u\in C}d_H(x,u)$, and $b(x)=\mathbf1_{\{d(x)\ge5\}}$. Here $d_H$ denotes Hamming distance. For each table, the nearest distance is at most six and equals six exactly when $x$ is the bitwise complement of a row, by `Cube.Optimal.six_iff` in `OptTail.lean`.

Define $h(z)$ by the weight $r$ of the word $z$.

$$
h(z)=
\begin{cases}
r-4 & 0\le r\le3,\\
1 & r=14,\\
0 & \text{otherwise}.
\end{cases}
$$

The key identity is

$$
d(x)-4-b(x)=\sum_u c(u)h(x\oplus u).
$$

Indeed, through distance three only one row can contribute, by minimum separation seven. The left side vanishes at distances four and five. At distance six the complementary row contributes exactly one. These cases exhaust the cube.

Average over the random choices and put $m(u)=\mathbb E[c(u)]$. The result is an XOR convolution equation

$$
(m*h)(x)=\frac{887}{256}-4-\frac{43}{1024}=-\frac{591}{1024}.
$$

The constant function $m=1/1024$ solves this equation because

$$
\sum_z h(z)=-4-3\binom{14}{1}-2\binom{14}{2}-\binom{14}{3}+1=-591.
$$

This solution is unique. Each sign function $\chi_v(z)=(-1)^{v\cdot z}$ is an eigenvector of convolution by $h$, with eigenvalue $\sum_z h(z)\chi_v(z)$. **Every eigenvalue is odd**, since replacing any integer by its negative changes the sum by an even number. The sign functions form an orthogonal basis. For distinct $v,w$, toggling a coordinate where $v,w$ differ pairs opposite contributions to the inner product. Thus there are no zero eigenvalues.

It follows that every word belongs to the random reader table with probability $1/1024$. For any fixed input and $r=0,1,2,3$, the chance of exactly $r$ errors is $\binom{14}{r}/1024$ by disjointness of the radius-three balls within each table. The six-error probability is $1/1024$ by the complement rule. Subtracting this from the threshold probability gives $42/1024$ for five errors, and the remaining $511/1024$ belongs at four.

## Public randomness

Given the public outcome, the two parties' private choices are independent. Their deterministic functions come from finite sets. At almost every public outcome, each active writer can be paired with every active reader and the pair must be optimal. By [reader uniqueness](RIGID.md), all such readers coincide, so the table is fixed by the public outcome. For a continuous public source one can equivalently group the outcomes by the resulting finite-valued table.

Each specific table occurs with probability at most the probability that any one of its rows occurs, which is $1/1024$. Each individual public outcome also has mass at most that number. For a discrete random seed $S$ with positive masses $p_s$,

$$
-\log_2\max_s p_s\ge10,
\qquad
H(S)=\sum_s p_s\log_2(1/p_s)\ge10.
$$

In the Shannon equality case all positive masses must equal $1/1024$. Overlap between two active tables would then give some word inclusion probability at least $2/1024$, so the tables partition the cube. A partition by translates of the punctured simplex is used in [AuditFair.lean](../lean/AuditFair.lean), proving attainability.

This result requires **both** optimal bounds. With either requirement alone, the inversion above has an additional unknown function. For the threshold alone [the fair-bit bound](RIGID.md) remains valid, as does the [fixed simplex translation argument](ACCESS.md) for either criterion.

## Formal scope

[AuditBalance.lean](../lean/AuditBalance.lean) imports [AuditMixed.lean](../lean/AuditMixed.lean). In namespace `Cube.Audit.Balance` the theorems `centers`, `weight_bound` and `joint_histogram` prove the exact center weights, upper bound on each individual seed weight and full distribution for nonnegative integer seed weights. Probabilities require a positive total. Clearing denominators includes finite rational mixtures. The extension to real weights, the reduction of private choices and the entropy conclusions use the arguments above. The three formal statements report only `propext` and `Quot.sound`.

The formal proof verifies an explicit integer inverse instead of diagonalizing the operator. It supplies a radial function $K$ and checks by the two-distance recurrence in `Inter.lean` that for every $x,z$,

$$
\sum_y K(d_H(y,x))h(y\oplus z)
=19\,718\,226\,149\,706\,513\cdot\mathbf 1_{\{x=z\}}.
$$

The literal coefficients of $K$ can be checked directly regardless of how they were found.

No assertion of historical priority or independent review is made.
