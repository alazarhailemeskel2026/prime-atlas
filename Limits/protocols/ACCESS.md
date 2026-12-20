# Four transmitted bits, one question later

**Domain** · Classical random-access codes, shared randomness and Hamming distortion.

Suppose a sender reads fourteen binary flags and can send only four bits. After the message leaves, a receiver asks for just one particular flag. In the prime example, the flags say which of fourteen sites after the starting prime are themselves prime. The sites run from $+4$ to $+88$.

**For every fixed input, the answer to any fixed single-position query can be recovered with probability $2697/3584$, about 75.2511%**, provided the parties share randomness independent of the input and request. This is optimal. The same message gives a full approximate reconstruction with at least ten correct flags with probability $981/1024$, about 95.8008%.

The two percentages concern different events. The first is the probability of getting one specified answer right. The second is the probability that at least ten of all fourteen answers are right. Errors across positions are correlated. The request must be independent of the random choices. Someone who can inspect the mistakes and then select one of them can force a different outcome.

## What the sender and receiver must share

| Random resources | Optimal minimum success on an individual position | Probability of at most four row errors for the displayed scheme |
|---|---:|---:|
| 10 shared fair bits, deterministic thereafter | $770/1024$ | $981/1024$ |
| 10 shared fair bits, plus a uniform sender-only choice among seven | $2697/3584$ | $981/1024$ |
| 7,168 equiprobable shared choices, deterministic thereafter | $2697/3584$ | $981/1024$ |

Four bits are transmitted in every case. Shared randomness is assumed available in advance. If the sender must also transmit a fresh ten-bit shift for a single row, those ten bits use up all the savings. Reusing one independent random shift across fixed rows preserves the individual guarantees but may correlate errors between rows.

The decoder can answer each question directly. It knows the four-bit message and shared shift. It has no access to the original word. Use the construction for approximate previews or a benchmark where errors have an explicit cost. A prime or composite decision requiring certainty still needs an exact test.

## The upper bound

Once all randomness has been fixed, the answer to each of fourteen possible questions about each possible message is a bit. Put the fourteen responses into a row. This gives sixteen rows, one per message. On a uniformly chosen question, an input reconstructed with $d$ mistakes has success probability $1-d/14$. This reduction is the classical average random-access objective in [Kondo et al., Theorem 5](https://arxiv.org/pdf/2604.21274#page=6).

By the [mean-error theorem](REVIEW.md), the total number of mistakes on all $2^{14}$ inputs is at least 56,768. Averaging this bound over any random strategy shows that the mean success over all input and request pairs is at most
$$
1-\frac{56{,}768}{14\cdot16{,}384}
=1-\frac{887}{3584}=\frac{2697}{3584}.
$$
Some input and request pair has success no better than the mean. With $N$ equally likely random choices and deterministic decisions once a choice is fixed, some pair has at least $\lceil887N/3584\rceil$ incorrect outcomes. At $N=1024$, this is 254.

The general use of a shared XOR mask and a random rotation to turn an average guarantee into a uniform one appears in [Ambainis et al., Lemma 1](https://arxiv.org/pdf/0810.2937#page=6). Below, the smaller mask and the tie decisions also give exact finite randomness counts. No quantum communication is assumed.

## A 10-bit shared shift

Label coordinates $j=1,\ldots,14$ using their four-bit binary expansions. Let $C$ be the sixteen words $c(m)_j=m\cdot j$ with dot product modulo two. Regard the message $m$ as an integer from 0 through 15. The four positions labelled 1, 2, 4 and 8 reproduce its low-to-high bits. All XOR operations below are componentwise.

For any word $z$, let $m_0$ be the four bits at those four positions. Then $z\oplus c(m_0)$ is zero at those positions. Delete the four zeros and call the resulting ten-bit quantity $\pi(z)$. Let $\ell(h)$ insert four zeros to undo this deletion. Thus the quotient $Q_{14}/C$ is a ten-dimensional binary vector space, indexed by $h=0,\ldots,1023$.

The sender and receiver share a uniform $h$. With input $x$, form $z=x\oplus\ell(h)$ and $u=\pi(z)$. For each class $u$ choose a minimum-weight error word $e(u)$ with $\pi(e(u))=u$. Such a word is called a coset leader. Then $z\oplus e(u)=c(m)$ for a unique $m$. Send those four bits.

The decoder's answer at label $j$ is
$$
(m\cdot j)\oplus\ell(h)_j.
$$
The error word for all fourteen positions is exactly $e(u)$. For fixed $x$, the label $u=\pi(x)\oplus h$ is uniform. All sixteen words in each class have the same distance to $C$. Dividing the optimal histogram by sixteen gives the exact distribution below for every fixed $x$, regardless of how nearest ties are broken.

| Errors | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Shifts | 1 | 14 | 91 | 364 | 511 | 42 | 1 |

There are 43 failures at the four-error threshold, and 3,548 mistakes in total across all shifts. [AuditFair.lean](../lean/AuditFair.lean) proves this histogram for the equivalent coordinate order with the four independent positions placed first.

## Balancing the requested flag

Nearest ties matter to the individual bits. The following finite algorithm is implemented in [access.js](access.js).

1. Start with the least message $m$ minimizing the weight of $\ell(u)\oplus c(m)$ for each class $u$. Count how many chosen error words use each column.
2. Process the classes in increasing integer order, with lower-position bits first in the binary numbering. Temporarily remove the current error word from the column counts. Score every tied minimum-weight choice by the sum of the remaining counts in its support. Keep the current word if it already minimizes the score. Otherwise choose the least message attaining the minimum. Restore the chosen word to the counts.
3. Repeat step 2 once.

There are 778 classes with no tie and 246 with ties. Direct evaluation gives the following column counts, in order from label 1 through label 14.
$$
(253,254,253,254,253,254,253,\;253,254,253,254,253,254,253).
$$
The two halves both sum to 1,774. With this deterministic table the worst requested bit is wrong for 254 of 1,024 choices, exactly the rounding lower bound. This is a certified finite construction. There is no general claim that two passes of this algorithm balance other codes.

### Keeping the receiver fixed

Let $R$ move labels around the two cycles
$$
(1,2,4,3,6,7,5),\qquad(14,13,11,12,9,8,10).
$$
These cycles extend to an invertible linear transformation of the four-bit coordinate labels. It sends basis labels $1,2,4$ to $2,4,3$ and fixes label 15. The second cycle follows by adding 15 to each label in the first. This coordinate permutation sends $C$ to itself because composing a binary linear functional with the inverse permutation of labels gives another linear functional.

The sender alone draws $k$ uniformly in $\{0,\ldots,6\}$, independently of the shared shift. For each class, use the error word obtained by rotating the entire leader table by $R^k$. More explicitly, move the leader $e(u)$ to the class $\pi(R^ke(u))$, assigning that class the leader $R^ke(u)$. The labels still run through all classes, and the leaders retain their minimum weights.

Each requested position now experiences all seven column counts in its half. Across the $7\cdot1024=7168$ equally likely pairs $(k,h)$ it is wrong exactly 1,774 times. Hence its success probability is $5394/7168=2697/3584$. The decoder still uses exactly the same single-coordinate formula. It never needs to learn $k$.

### Any public choice count divisible by 1,024

A separate [implementation](round.js) uses $N=1024r$ equally likely public choices, no private randomness, and works for every positive integer $r$. Group the choices into $r$ sets of 1,024. In set $k$ permute the six columns with count 254 onto six consecutive positions starting at $6k\bmod14$, using zero-based positions. Both sides know the permutation. The remaining eight positions have count 253.

In the first $r$ sets, the six extra counts visit the positions in a single cyclic sequence of length $6r$. Therefore the maximum error count of any requested position is
$$
253r+\left\lceil\frac{6r}{14}\right\rceil
=\left\lceil\frac{887N}{3584}\right\rceil .
$$
This meets the rounding lower bound. In particular it gives the exact optimum with any fixed budget of at least ten shared fair bits and no other coins.

## How much randomness is necessary?

**Equiprobable public choices.** Achieving both unrestricted optima forces every fixed input and requested position to have the precise optimal success rate, since the worst-case bound already equals the corresponding uniform average bound. If all randomness consists of $N$ equally likely choices, $N$ must be divisible by both 1,024 and 3,584, the reduced denominators of the two error rates. Their least common multiple is 7,168. The constructions above attain it. A fixed finite number of fair bits alone cannot produce the unrestricted per-bit optimum because 3,584 contains a factor of seven.

**Shared fair bits plus private randomness.** Ten shared fair bits are also necessary to attain both unrestricted optima when the parties may make independent private choices. Here is why. Equality in the per-bit average forces every deterministic sender and receiver pair with positive joint probability to achieve minimum total error. The set of possible deterministic functions is finite, so this argument also applies to continuous random sources by grouping identical functions.

Fix a shared outcome and a sender $a$ used with positive conditional probability. Any two positive-probability receivers $f,g$ at that outcome are both optimal with $a$ by conditional independence. Their tables have minimum separation seven. Every word within three errors of $f(i)$ must be sent as $i$, since that is its unique closest row. The same applies to $g(j)$. Therefore $d(f(i),g(j))\ge7$ whenever $i\ne j$. Otherwise their radius-three balls intersect.

Extend both tables to fifteen-bit words of even weight by adding the parity bit. Every pair of distinct rows within each extended table is eight apart, so every column contains eight ones. To see this, the total over unordered pairs is $120\cdot8=960$, and a column contributes at most $8\cdot8=64$. All fifteen columns must reach that maximum. The sum of distances from the extension of $f(i)$ to all sixteen extended rows of $g$ is consequently 120. The fifteen off-diagonal distances are at least eight each, exhausting the entire sum. Hence $f(i)=g(i)$ for every $i$.

The receiver is now fixed given the shared outcome. Private sender randomness can choose between nearest ties, all giving the same error count on each input. Thus the event of five or more mistakes depends only on the shared outcome and the input. Its required probability $43/1024$ forces at least ten shared fair bits. The key rigidity statements are in [AuditMixed.lean](../lean/AuditMixed.lean). The reduction from arbitrary random choices to their finite distributions on deterministic functions is the averaging argument above.

This lower bound concerns independent private randomness and a fixed number of shared fair bits. It does not establish a minimum entropy for general unequal probabilities.

## A further restriction for translated simplex lists

If only translates of this particular simplex list are used, even arbitrary unequal probabilities on its 1,024 distinct translates must be uniform to reach either worst-input optimum. Write $p$ for the distribution on the quotient, $d(u)$ for its nearest error count and $b(u)=\mathbf1_{\{d(u)>4\}}$. The expected nearest loss and failure rates are the XOR convolutions $p*d$ and $p*b$. For either target to be optimal its convolution must be constant, because its average is fixed. An encoder that chooses more costly rows cannot lower these averages.

For a function $g$ write $\widehat g(v)=\sum_u(-1)^{u\cdot v}g(u)$. Every coefficient of $b$ is odd, since $b$ has 43 ones. Direct evaluation of $d$ gives its coefficient at zero as 3,548 and the following nonzero-frequency counts.

| Coefficient | −124 | −36 | −12 | −4 | 4 | 20 | 28 | 36 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Frequencies | 28 | 77 | 56 | 420 | 252 | 168 | 14 | 8 |

Neither transform has a zero. Transforming the convolution equation forces every nonconstant coefficient of $p$ to vanish. Fourier inversion therefore makes $p$ uniform. This argument keeps the underlying simplex orientation fixed.

## Verification and example

Run the two exhaustive checks with Node.js.

```powershell
node access-check.cjs --all
node round-check.cjs --all
```

The [first check](access-check.cjs) tests 117,440,512 encodings and checks the direct decoder for every message, shift and requested coordinate. It also verifies the spectrum above. The [second check](round-check.cjs) covers every input for the seven possible prefixes of one complete rotation cycle. Longer schedules repeat those seven sets.

In JavaScript, position zero means the first flag. The example below sends decimal message 10, written `1010` in binary. Its approximate row is 7858. This example deliberately includes an error at the first position. The probability guarantee describes the full random experiment.

```js
const A = require('./access.js')();
const message = A.send(5779, 123, 4);
console.log(A.read(message, 123, 0));
console.log(A.receive(message, 123));
console.log(A.frequencies(5779));
```

For the deterministic ten-shared-bit variant omit the third argument of `send`. For the exact unrestricted probability, the shift and the seven-way choice must be uniform and independent. In the prime-window collection, decimal word 5779 is a binary pattern identifier. Its bits select statuses at the fourteen offsets. The starting prime need not have the same decimal value.
