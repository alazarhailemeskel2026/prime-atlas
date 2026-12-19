# Prime Atlas

[allprimes.com](https://allprimes.com/) · [Explore the 32,768-point cube](https://allprimes.com/cube/) · [Try all 16,384 patterns](https://allprimes.com/#experiment) · [Review the proof](https://allprimes.com/#verify)

**How far can 17 guesses reach in a space of 16,384 binary strings?** Choose any 17 strings of length 14. At least 128 strings differ from **each** guess in at least five positions.

[Read the 14-page paper](Limits/Limits.pdf) · [Download the proof bundle](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Limits-proofs.zip) · [Inspect the Lean theorem](Limits/lean/S128Main.lean)

## The result

The binary covering number $K_2(n,r)$ is the fewest length-$n$ binary strings needed to put every such string within $r$ bit flips of a chosen one. The proof rules out 17 at length 14 and radius 4. A known cover with 28 words gives the other endpoint.

$$18 \leq K_2(14,4) \leq 28.$$

| Number of guesses | Result over the 16,384 possible inputs | Status |
| --- | --- | --- |
| 16 | At least 688 misses. Equality holds exactly when every pair of guesses differs in 7 or 8 positions. | Sharp |
| 17 | At least 128 misses. | Lower bound. Sharpness unknown |
| 28 | An explicit list covers every input. | Earlier construction, checked here |

A miss means that the closest guess still has five or more wrong bits. No linearity or symmetry is assumed. The exact value of the covering number remains open in this work.

[Kéri's binary table, page 2](https://old.sztaki.hu/~keri/codes/2_tables.pdf#page=2) gives **16 to 28**. [Gijswijt and Polak, Table 5](https://arxiv.org/pdf/2504.01932v2#page=22) also give a lower bound that rounds up to 16. The lower bound of 18 improves on those entries. Page 2 of the [paper](Limits/Limits.pdf) explains the older result for the specific simplex construction achieving 688. The unrestricted bounds and equality characterization are open for independent review. Historical priority is unconfirmed.

## How prime maps led here

The 3D atlas groups **252,252,704,148,404 primes below 2⁵³ into 4,096 regions**. Each region has an exact count. A separate experiment asks what can happen at 14 fixed offsets from a prime $p$.

```text
+4  +12  +22  +28  +34  +42  +48  +60  +64  +70  +72  +78  +82  +88
```

For a prime at an offset write 1, and for a composite write 0. [The data](Limits/anchors.txt) give a prime anchor for **every** possible word. For example, `p = 1,895,359` produces all zeros and `p = 604,069` marks only +4. The examples establish occurrence. They say nothing about equal frequencies in natural samples.

A sender who knows the whole word can transmit just four bits to a receiver. This permits at most 16 reconstructed words. Finding the fewest errors becomes a covering problem. From here, the proof works on the full binary cube independently of the prime data.

## Check the proof

Start with pages 1–2, then see pages 7–10 for the 17- and 28-word cases. The [standalone Lean 4.24.0 sources](Limits/lean/) use the standard library. The formal entry points are [`uncovered14` and `covering14`](Limits/lean/S128Main.lean), [the optimal 16-word case](Limits/lean/OptMain.lean), and [the 28-word witness](Limits/lean/M5UpperList.lean).

From a clone of this repository or an extracted proof bundle, enter the `Limits` directory. Run the commands separately according to the check you want.

```sh
cd Limits
python -B build.py --replay
python -B run.py
python -B sieve.py
```

- **Formal proof** · The first Python command rebuilds 98 modules using [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and replays them over their imports. See the [build log](Limits/Lean-check.txt).
- **Finite arithmetic** · The second uses Python 3.10+ and Node.js for independent certificate and construction checks. Add `--all` to include the exhaustive protocol tests.
- **Prime witnesses** · The last checks the 16,384 disjoint intervals by a segmented sieve using the Python standard library. It is separate from the proof of the covering number.

[Detailed instructions](Limits/README.txt) · [Checksums](Limits/SHA256SUMS.txt) · [Arithmetic log](Limits/Certificate-check.txt) · [Sieve log](Limits/Prime-check.txt)

## One pattern, two futures

Each of the 16,384 original patterns has two starting primes whose prime positions match through +89. At +90, one gives a prime and the other gives a composite. The [interactive cube](https://allprimes.com/cube/) shows all 32,768 examples. Choose **Replay split** to follow a pattern from the original map to both endings.

[Try pattern #148](https://allprimes.com/cube/#w=148) · [Read the construction and run the checks](research/windows-15/) · [Inspect the paired data](research/windows-15/pairs.tsv) · [Viewer source](web/cube/)

## Explore the map

- [Rotate the atlas](https://allprimes.com/atlas/#view=54) or [inspect all 4,096 census intervals](census/intervals.csv).
- [Compare two prime neighborhoods](https://allprimes.com/Prime%20Atlas%20-%20Coordinates.html#space/first/shapes/mirror) and [explore the other studies](https://allprimes.com/#explore).
- [Offline 3D viewer, 31 MB](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Prime-Atlas.zip). Extract the archive and open `Prime Atlas.html`.
- [Viewer build sources and data, 36 MB](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Prime-Atlas-build.zip). Extract separately and run `node source-check.cjs --build` with Node.js 22 or newer inside the extracted folder. It recreates the viewer and compares its hash with the release. [Download checksums](downloads/SHA256SUMS.txt).

The [website files](web) include the landing page, all prime witnesses, and the smaller interactive studies. To run the whole site locally, extract the offline viewer, copy `Prime Atlas.html` to `web/atlas/index.html`, then run `python -m http.server 8000 --bind 127.0.0.1 --directory web` from the root of this repository. Open `http://127.0.0.1:8000/`. The hosted edition splits the same atlas data into smaller files for delivery.
