# Running the code

You need Python 3 with NumPy and Numba. `n2_bruteforce.py` and `enumerate_fg.py` use only the standard library and NumPy.

The programs limit Numba to 8 threads and lower their own process priority on Windows. Run them from a scratch directory, because some of them write their output arrays to the current directory:

```sh
mkdir runs && cd runs
```

| Command | What it does | Time (desktop CPU) |
|---|---|---|
| `python ../code/n2_bruteforce.py` | Computes δ⁻(2,2) = 1 from the definition: all 256 maps and all 24 relabellings. | seconds |
| `python ../code/delta3.py` | Checks δ⁻(3,2) ≤ 2 by relabelling search over all 8⁸ maps, with early exit at in-degree ≤ 2. | minutes |
| `python ../code/delta3_exact.py` | Counts the maps of value 2 (260,512), with early exit at in-degree ≤ 1. The split of the other maps into values 0 and 1 printed here is not exact. Use `validate_n23.py` for that split. | ~1 min |
| `python ../code/validate_n23.py` | Computes the full distributions at n = 2, 3 with the cut criterion (Proposition 2.1 of the paper). | ~1 min |
| `python ../code/enumerate_fg.py 16` | Enumerates the unlabelled functional graphs on 16 points and checks their number (3,799,624) against the generating function and against Burnside's lemma. | seconds |
| `python ../code/check_distinct.py 16` | Checks with an independent canonical form that the enumerated maps are pairwise non-isomorphic (8 worker processes). | ~15 s |
| `python ../code/solve_classes.py 4` | Computes δ⁻(f) for every class at n = 4 with the cut criterion. For every class it then builds an explicit relabelling reaching the computed value and checks it from the definition. Writes `delta_classes_n4.npy` (byte-identical to `data/delta_classes_n4.npy`). Use argument `3` for n = 3. | ~10 s |
| `python ../code/bruteforce_n3_classes.py` | Checks the 951 classes at n = 3 against all 8! relabellings, without using the criterion. | minutes |
| `python ../code/bruteforce_witness.py` | Checks that δ⁻(f) = 3 for the n = 4 witnesses of Theorem 4.1, using all placements and not the criterion (output in `data/bruteforce_witness.log`). | ~30 s |
| `python ../code/describe_hard.py 4` | Lists the 93 classes of value 3 at n = 4. Needs `delta_classes_n4.npy` in the current directory: run `solve_classes.py 4` first, or copy it from `data/`. | seconds |
| `python ../code/dp_single.py` | Exact δ⁻(f) for a single map with N ≤ 64 states, by a tree/cycle dynamic program over achievable (\|C\|, α, β). It cross-checks the n = 4 class values, so it needs `delta_classes_n4.npy` in the current directory, and it checks the lower-bound family at n = 4, 5, 6. | ~1 min |

States are integers whose bit i is coordinate i. A map is listed as (f(0), …, f(N−1)).
