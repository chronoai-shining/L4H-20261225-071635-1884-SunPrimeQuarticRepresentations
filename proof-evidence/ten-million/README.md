# Prime–practical quartic representations through ten million

The Lean proof checks every positive input through ten million against the frozen predicate for [Sun’s first conjecture in A390818](https://github.com/oeis/oeisdata/blob/1e1949b90910bdfb004d00629912506087e5a27a/seq/A390/A390818.seq#L5-L7). It checks each prime coordinate separately and verifies the practical coordinate with a list of distinct increasing divisors. A soundness lemma gives all four witnesses whenever the coverage bit is set.

For the finite interval the only excluded bit is the one for zero. The conjecture requires positive inputs and a positive practical number. The second theorem gives an infinite family: $4^k$ is represented by choosing all three prime-restricted coordinates equal to one and the practical half equal to $2^k$. Lean proves that doubling a practical number preserves practicality.

The verifier reuses the construction from the [companion practical-coordinate certificate](https://github.com/lean4human/L4H-20261225-071635-1885-SunPracticalQuarticRepresentations/issues/2). The unrestricted conjecture remains open.

Use Lean 4.35.0 and the admitted Mathlib revision. First compile the frozen topic target to `Target.olean` on `LEAN_PATH`. Then compile `PrimePracticalVerifier.lean`, `PrimePracticalRange.lean`, and `PrimePracticalCoverage.lean` in order with `lean -t 0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. Run `leanchecker PrimePracticalCoverage`.

Run `python3 generate.py 10000000 regenerated.lean` to reproduce the certificate and compare `regenerated.lean` with `PrimePracticalRange.lean`.
