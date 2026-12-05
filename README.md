# Every Boolean network is isomorphic to one with a local function of at most three inputs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24854070.svg)](https://doi.org/10.5281/zenodo.24854070)

**Author** Keita Yamamoto · **DOI** _to be added after archiving_

Read the [paper](paper/main.pdf) or see the [LaTeX source](paper/main.tex).

## In plain words

Consider a machine with n switches, each switch 0 or 1. Every step, the machine moves from its current state to the next one by a fixed rule f. "Switch i looks at switch j" means: flipping switch j alone can change the next value of switch i. Renaming the 2ⁿ states does not change the machine's behaviour, but it does change which switches look at which. The question is how small the number of switches looked at by the "simplest" switch can be made by renaming. More precisely: what is the largest value, over all machines, of the best number achievable by renaming?

## Results

For maps f on {0,1}ⁿ and permutations π of the states, let δ⁻(f) be the least in-degree (loops counted) of a vertex of the interaction graph of π∘f∘π⁻¹, minimized over π. Let δ⁻(n,2) be the maximum of δ⁻(f) over all f. Bridoux, Perrot, Picard Marchetto and Richard (JCSS 2023, arXiv:2301.01958) proved 2 ≤ δ⁻(n,2) ≤ 5 for n ≥ 3. They asked whether δ⁻(n,2) is constant, and if so which value it takes.

- **δ⁻(n,2) = 3 for every n ≥ 4.** Also δ⁻(3,2) = 2 and δ⁻(2,2) = 1. So the sequence is constant from n = 4 on.
- **Upper bound (all n ≥ 3).** A parity argument with polynomials over F₂ (Chevalley–Warning type) shows something about every map. It has a set C containing half of the states such that the numbers of arcs leaving and entering C are both divisible by 2ⁿ⁻³. Relabelling then gives a coordinate that depends on at most three inputs.
- **Lower bound (n ≥ 4).** Take a fixed point with incoming paths of lengths 2ⁿ⁻¹−1 and 1. Make every other state a fixed point. In every relabelling of this map, every coordinate depends on at least three inputs.
- **Strict in-degree** (loops not counted): the corresponding value is 2 for every n ≥ 4.
- **Cut criterion.** δ⁻(f) ≤ d holds exactly when there is a balanced set C whose crossing-arc counts (α, β) satisfy one of two divisibility conditions.

## Verification

- **Separate checks.** Claude verifier agents checked the cut criterion, both bounds, and the computations in separate contexts with their own programs. Their programs are in [`verify/`](verify/).
- **Blind reviews.** Codex `gpt-6.2-astra` ran two cross-model blind reviews in isolated folders. One covered the lower bound, together with an independent exhaustive search at n = 4. The other covered the upper-bound proof, together with explicit relabellings checked from the definition for n = 3, 4, 5.
- **Lean.** The statement "δ⁻(n,2) = 3 for every n ≥ 4" is proved in Lean 4 with Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. See [`lean/`](lean/README.md).
- **n = 4 by computer.** All 3,799,624 conjugacy classes of maps on 16 points (OEIS A001372) were enumerated and decided. For each class, an explicit relabelling attaining the computed value was built and checked from the definition.

The paper's "Use of AI tools" section records what each effort checked.

## AI use

AI agents found the results, checked the proofs and computations, and drafted the manuscript. The upper-bound proof was found by Codex (`gpt-6.2-astra`). Claude Code agents wrote the Lean formalization. The human author did not verify the proofs or computations line by line, and takes responsibility for the content.

## Files and citation

- [Code and reproduction commands](code/README.md)
- [Independent verifier programs](verify/README.md)
- [Lean formalization](lean/README.md)
- [Data](data/README.md)
- [SHA-256 manifest](SHA256SUMS) for all payload files. Run `sha256sum -c SHA256SUMS` from the release root.
- [Citation metadata](CITATION.cff) and [license](LICENSE). Code and Lean files are under the MIT license; data and documents are under CC BY 4.0.

Earlier papers in this series: [super-dependent-sbox](https://github.com/family36/super-dependent-sbox) and [dependency-matrices](https://github.com/family36/dependency-matrices).
