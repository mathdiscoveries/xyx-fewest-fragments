# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of the finite computations listed below for the xyx-fewest-fragments manuscript. | Sections 1, 2, 3, 4, 7 | 33 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-26-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ed25da116dc7c0343f22e353b25554ed13d318ac7a8bdde307a590ec9e55679d`; of this copy: `e57728c99efa88fe3ac9cab81508331fe285be881769fdbda97aa51c39ca72e8`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `1b4e070873a5e728a842679c11a49d720372430d134e3d94e7a445cf388a165f`; of this copy: `cae853ee1415fe38e947c1240a1c7d85ccdef5dce5a9ec96fdb5213b99557165`.
