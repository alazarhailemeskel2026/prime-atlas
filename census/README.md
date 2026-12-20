# Prime census

The 4,096 rows in [intervals.csv](intervals.csv) partition the integers in $[0,2^{53})$. Each row covers exactly $2^{41}$ integers, including its lower endpoint and excluding its upper endpoint. The integer at an internal boundary is a multiple of $2^{41}$, so these conventions give the same prime counts as the original right-inclusive intervals. The table uses exact decimal integers throughout.

Each prime count is a difference of two values of the prime counting function, computed with Meissel’s identity. The grand total is **252,252,704,148,404**. The first point represents 80,316,571,436 primes. The 3D point coordinates follow the order implemented in [cube-order.js](cube-order.js). The mapping is invertible on intervals. It does not distinguish the individual primes inside a single interval.

The torus and sphere change the positions of the points. Color encodes the rank of a region's prime count, from blue to orange. A shape in one layout can be a consequence of the choice of coordinates.

The [prime pattern examples](../Limits/anchors.txt) are a separate set of short intervals, some outside the census range. The covering proof uses all binary strings, independently of their locations or observed frequencies.
