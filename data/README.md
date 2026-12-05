# Data

| File | Contents |
|---|---|
| `delta_classes_n3.npy` | δ⁻(f) for each of the 951 classes at n = 3. The order is the enumeration order of `code/enumerate_fg.py` with N = 8 (int8). |
| `delta_classes_n4.npy` | δ⁻(f) for each of the 3,799,624 classes at n = 4, in the enumeration order with N = 16 (int8). Distribution: 1,017,852 / 2,778,320 / 3,359 / 93 for values 0 / 1 / 2 / 3. |
| `hard_classes_n4.txt` | The 93 classes with δ⁻(f) = 3 at n = 4, with a representative map and a description of its structure. All consist of one component with 9 or 10 states, plus isolated fixed points. |
| `bruteforce_witness.log` | Histograms of the minimum in-degree over all placements, for several n = 4 witnesses and one control map, computed without the cut criterion. |
| `verify_all4.log` | Output of `verify/vub_all4.py`. |

States are integers whose bit i is coordinate i.
