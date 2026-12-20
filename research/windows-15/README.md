# Two endings for every 14-bit prime pattern

[Open the cube](https://allprimes.com/cube/) · [Source](../../web/cube/) · [Paired examples](pairs.tsv) · [Raw data](../../web/cube/switches-15.json)

**Domain** · Ordinary positive primes and finite binary patterns.

For a starting prime $p \equiv 109 \pmod{210}$, record which of the following offsets give a prime when added to $p$.

```text
+4  +12  +22  +28  +34  +42  +48  +60  +64  +70  +72  +78  +82  +88  |  +90
```

A 1 means prime, a 0 means composite. Every one of the $2^{15}=32{,}768$ words has a distinct example with $p \le 749{,}041{,}670{,}539{,}093{,}999$. Every unlisted position from +1 through +90 is composite in these examples.

## From a pattern to its two endings

Each row of [pairs.tsv](pairs.tsv) gives two different starting primes with the same prime positions through +89 and opposite results at +90. The smaller starting prime in every row matches the corresponding entry in the [original 14-bit dataset](../../Limits/anchors.txt). Of these original examples, 3,525 have a prime ending and 12,859 have a composite ending.

[Pattern #148](https://allprimes.com/cube/#w=148) has the shared word `00101001000000`. In the first 89 positions, only +22, +34 and +60 are prime.

| Starting prime | Prime positions from +1 to +89 | Number at +90 | 15-bit word |
| ---: | --- | --- | --- |
| 685,759 | +22, +34, +60 | 685,849 is prime | `001010010000001` |
| 705,499 | +22, +34, +60 | 705,589 = 53 × 13,313 | `001010010000000` |

The two examples show why the shared history plus the residue class alone cannot always determine the next bit. An algorithm that sees only those inputs must give the same deterministic prediction for both members of a row. It gets exactly one right in each pair. This deliberately balanced sample does not estimate natural frequencies. The finite result neither establishes infinite recurrence nor changes the separate covering bound for 14-bit strings.

## Geometry

Read the bits from the earliest offset on the left, with bit 0 representing +4. The pattern number $m$ gives bit $j$ weight $2^j$. The JSON array `small` stores the composite ending at index $m$ and the prime ending at $m+16384$. Read the values as exact integers. Large entries are decimal strings. Import all TSV columns as text to preserve leading zeros and all digits.

Distribute the bits to x, y and z in turn, most significant Gray digit first on each axis. Decode each axis from reflected Gray code. The old grid is $32 \times 32 \times 16$. The new bit $b$ appends one low Gray digit to z. Its position in the [full cube](https://allprimes.com/cube/#w=148&view=cube) is

$$
(x,y,z) \longmapsto (x,y,2z+((z\bmod 2)\oplus b)).
$$

Both children keep the same x and y and occupy neighboring z cells. Dividing the new z coordinate by two and rounding down recovers the parent layer. All 95,232 unit edges of the full cube flip one bit each. The split layout separates the two endings to make the pairing visible. The geometry comes from our choice of coordinates. The arithmetic result is that actual prime windows occupy every cell.

## Reproduce the check

From the repository root with Node.js 22 or newer, run

```sh
node --single-threaded research/windows-15/verify.cjs
```

The checker validates the original anchors, all pair rows, the bijection between words and cells and all axis edges. It then independently sieves 91 positions per example, including the starting prime. A complete run checks 2,981,888 positions and counts 278,528 prime positions with multiplicity. It uses no network access or third-party packages.

For a quick check of the data and geometry only, append `--pairs-only`. That option skips the primality tests.

To run the viewer locally, serve the `web` folder with `python -m http.server 8000 --bind 127.0.0.1 --directory web` and visit `http://127.0.0.1:8000/cube/`.
