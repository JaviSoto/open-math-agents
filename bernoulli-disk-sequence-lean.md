# Checking every term of A284849 in Lean

The [unit-disk proof](bernoulli-disk-lean-284849.md) handles all degrees $n\ge29$ directly. Four additional modules cover the finite prefix and prove the complete formula, both sharp cutoffs and Colin Barker's generating function for [A284849](https://oeis.org/A284849):

| Lean module | What is checked |
| --- | --- |
| [BernoulliDiskFinite284849.lean](BernoulliDiskFinite284849.lean) | A rational disk test using simultaneous Horner evaluation of $P,P'$ and a uniform bound for $P''$. Distinct disks isolate distinct roots; the degree bound exhausts the entire multiset, including multiplicities. The disk at $+1$ is classified by exact evaluation. |
| [BernoulliDiskTable284849.lean](BernoulliDiskTable284849.lean) | The rational coefficients are identified with the actual Bernoulli numbers using their triangular recurrence, then with Mathlib's polynomial. |
| [BernoulliDiskRows284849.lean](BernoulliDiskRows284849.lean) | The kernel checks 406 rational root disks in degrees 0 through 28. |
| [BernoulliDiskSequence284849.lean](BernoulliDiskSequence284849.lean) | The original sequence, tail from 18, recurrence from 22, failures at 17 and 21, and identity of formal power series over the integers. |

To check everything from scratch, set the source directory and run the following in the [pinned FormalConjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66):

~~~sh
export src=/absolute/path/to/these/sources
lake env bash -ec '
  out=$(mktemp -d)
  trap '\''rm -r "$out"'\'' EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  for part in Approx Local Grid Boundary Count Finite Table Rows Sequence; do
    mod=BernoulliDisk"$part"284849
    lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean"
  done
  printf "%s\n" "import BernoulliDiskSequence284849" \
    "#print axioms OMA.BernoulliDiskSequence284849.exact_count" \
    "#print axioms OMA.BernoulliDiskSequence284849.generating_function" \
    "#print axioms OMA.BernoulliDiskSequence284849.sharp" | lean --stdin
'
~~~

All three audit lines report only the standard Lean axioms: `propext`, `Classical.choice` and `Quot.sound`. Python is unnecessary for verification. To regenerate the proposed disks, place [the generator](bernoulli_disk_certificates_284849.py) alongside [the independent Schur check](bernoulli_disk_284849.py) and run `python bernoulli_disk_certificates_284849.py` with python-flint installed. FLINT supplies centers, not the proof that their disks contain the roots.
