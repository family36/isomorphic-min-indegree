# Independent verifier programs

The programs in this folder were written by verifier agents in contexts separate from the ones that found the results. Each was written from the problem definitions and the claim under review. They import `../code/enumerate_fg.py` only to obtain the list of class representatives.

| Command (from this folder) | What it checks |
|---|---|
| `python theory.py` | Compares the cut criterion (A)/(B) with the definition. It covers all cases at n = 2, 3, 4, and the cases of value at most 3 at n = 5. |
| `python n3all.py` | Recomputes the distribution of δ⁻(f) over all 8⁸ maps at n = 3. |
| `python upper.py` | For every class at n = 4, builds a relabelling and counts input dependencies from the definition. It also counts the classes with Burnside's lemma. |
| `python vub.py` | For about 1,200 random and adversarial maps each at n = 3, 4, 5, and for the 93 hard classes at n = 4 and their lifts, does three things. It finds a balanced C with α ≡ β ≡ 0 (mod 2ⁿ⁻³), builds the relabelling π, and checks from the definition that some coordinate of π∘f∘π⁻¹ has in-degree at most 3. |
| `python vub_all4.py` | Checks that every class at n = 4 has such a set C. It also checks the parity step of the proof: for every class at n = 4, and for 12 maps at n = 5, the number of such sets avoiding a fixed state is odd. Its output is in `data/verify_all4.log`. |
| `python anf.py` | Computes the exact algebraic normal form of the indicator polynomial P of Theorem 3.3 for small n. Its degree equals the bound 7m − 4. |
