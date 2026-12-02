import OMAStatements.S_oeis_a283814
import Mathlib

/-!
The statement is a finite computation: the primes below `300`, the number of ways to write
`2 * prime(m)` as a sum of two primes for `m ≤ 20`, and the first ten entries of the rows for
`n = 1, …, 12`. The kernel evaluates it directly (`decide +kernel`, no `native_decide`).
The table of ways for `m = 1, …, 20` is `1, 1, 2, 2, 3, 3, 4, 2, 4, 4, 3, 5, 5, 5, 5, 6, 6, 4, 6, 8`,
so the rows begin `1, 2 | 3, 4, 8 | 5, 6, 11 | 7, 9, …`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := by
  decide +kernel
