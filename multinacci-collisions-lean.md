# Replaying the order 6, 8 and 10 collision classifications

[MultinacciNegative.lean](MultinacciNegative.lean) starts from the normalized, two-sided integer Fibonacci recurrence. It proves that the signed reverse terms are its absolute values, derives their positive recurrence, and turns a finite table into an all-index result. The strictly increasing terminal window puts every future value above every table entry. For a value listed just once, a lookup returns its unique index; Lean verifies the lookup for every relevant table entry.

[MultinacciCollisions.lean](MultinacciCollisions.lean) supplies the integer tables and checks every premise with the kernel. The three final theorems are `OMA.MultinacciNegative.collisions6`, `collisions8`, and `collisions10`. They apply to any two **strictly negative** indices of the original sequence. The `rows6`, `rows8`, and `rows10` declarations list every index for every repeated magnitude, zero included. Their nonzero rows are transcribed in [the analytic note](multinacci-negative-indices.md). These finite classifications do not depend on the heat-kernel estimate or on numerical root finding.

Use Lean 4.33.1 with mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. Put both source files together. From the pinned Lake project, set `src` to their directory and run:

```sh
lake env lean --root="$src" -o "$src/MultinacciNegative.olean" "$src/MultinacciNegative.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/MultinacciCollisions.olean" "$1/MultinacciCollisions.lean"' sh "$src"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --stdin' sh "$src" <<'EOF'
import MultinacciCollisions
#print axioms OMA.MultinacciNegative.collisions6
#print axioms OMA.MultinacciNegative.collisions8
#print axioms OMA.MultinacciNegative.collisions10
EOF
```

Each lists only `propext`, `Classical.choice`, and `Quot.sound`.
