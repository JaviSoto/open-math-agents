# Reusing Lean imports across arithmetic certificates

The generated arithmetic proofs for a fixed exponent of seven used to start
a separate Lean process for each small interval. For a measured high-pole
block the imports alone took 35.88 seconds; checking one eight-row block
took 36.74 seconds. A module containing eight such kernel checks covered 64
rows in 83.97 seconds, with a maximum resident size of about 7.6 GiB. The
arithmetic slices remain small. Only their imports and the compiler startup
are shared.

[`prime_count_screen_245212.py`](prime_count_screen_245212.py) adds
`--group-kernel` for missing post-pole windows. It keeps individual imports
when any checked object in the outer window already exists. Existing
invocations without the new flag keep their original generated leaves.
The exponent-116 replay now uses 2,445 grouped imports and retains 115
previously checked individual arithmetic leaves. The complete row is
still being checked. Three sampled groups for exponent 121 passed the
kernel before starting that full replay.

For an existing task cache with the prerequisite modules (the
[exponent-117 archive](rank-three-seven-exclude117-245212.tar.gz) contains
the arithmetic and replay dependencies), generate the grouped window,
then use the [replay tool](restore_lean_prefix_245212.py) from the pinned
checkout:

```sh
python3 prime_count_screen_245212.py 121 121 --hybrid --split --count-tail \
    --group-kernel --span 120 --auto-high-lines 350 --short-residue \
    --lean-dir "$cache" --window-dir "$cache"
cd "$formal_conjectures_checkout"
lake env python3 "$source_dir/restore_lean_prefix_245212.py" \
    --cache "$cache" --jobs 2 --memory 8192 --keep-going CountHybridA121
```

`line_modules` also supports multiple small high-pole arithmetic checks in
one generated Lean file. [HighLineCutoff245212.lean](HighLineCutoff245212.lean)
proves that an older wide `line` interval can be filled in automatically
beyond the stronger Euler cutoff. In the order-11 example with anchor
$139^{26}$ and middle prime 13, the bound drops from 28,742 to 15,567.
The first high-side group and one near the old expression's new upper end
passed with 64 rows per file and eight per kernel check. Exact interval
joins preserve all bounds, and these changes add no new axioms.
