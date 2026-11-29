# PNG Squeezer

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Berthold-tech/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Berthold-tech/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG re-encoder for the make.fun bounty `png-squeeze-01-run-20261127`: it reads each 1280×720 screenshot from `/input/<id>/image.png` and writes a much smaller, pixel-exact PNG to `/output/<id>/image.png` — every channel of every pixel, including the RGB of fully transparent pixels, decodes back exactly.

## How it works

- **Decode + analyse.** The input PNG is decoded to RGBA with a self-contained decoder. One pass over the pixels counts distinct colours (up to 256), and detects grey (`R=G=B`), opaque, and single-transparent-key images.
- **Per-image colour form.** Palette (type 3, entries ordered by frequency or by luminance, transparent entries first) when the image has ≤256 colours; grey (type 0) or grey+alpha (type 4) when every pixel is grey; RGB (type 2) or RGBA (type 6) otherwise; a `tRNS` key replaces the alpha channel when every non-opaque pixel is one exact fully-transparent value.
- **Adaptive filters.** Each form is screened with fixed filters, the minimum-sum heuristic, the fewest-distinct-pairs heuristic, and per-row brute force (each row's five filters weighed by real deflate cost after the previous 32 KiB); the winner is picked by zlib level 6 size including PLTE/tRNS chunk bytes.
- **Optimal-parsing DEFLATE (the main squeeze).** A from-scratch DEFLATE writer: hash-chain LZ77 search (18-bit trigram hash, forward-run and vertical row-repeat candidates, adaptive chain depth — deep only where the best match is still short), shortest-path (dynamic-programming) parsing against a Huffman cost model, iterated twice (fixed costs, then dynamic costs from the first pass's frequencies), fixed-size blocks each emitted as fixed or dynamic Huffman, whichever is fewer bits. Falls back to zlib level 9 on the same filtered data if anything unexpected happens.
- **Deterministic.** Every budget (chain depth, block size, iteration count) is a fixed function of the input size — no clock, no randomness, no environment reads. Two runs write byte-identical outputs.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/image.png` for `i001`–`i008` (or `$MAKEFUN_INPUT_DIR` / `$MAKEFUN_OUTPUT_DIR` locally) and writes `/output/<id>/image.png`. Pure Node 22, standard library only, no dependencies, no install step, no network. Runs the practice set in ~42 s on one CPU, inside the 60 s wall budget.

## Practice-set result (measured locally, kit checker)

| Instance | Bytes | Points |
|---|---:|---:|
| i001 | 12,422 | 722.012 |
| i002 | 52,524 | 697.403 |
| i003 | 100,081 | 714.931 |
| i004 | 100,407 | 727.672 |
| i005 | 17,691 | 701.578 |
| i006 | 171,664 | 715.708 |
| i007 | 63,262 | 677.272 |
| i008 | 24,842 | 715.526 |
| **Mean** | | **709.013** |

All 8 instances valid and pixel-exact; determinism verified over two runs (8/8 outputs byte-identical).
