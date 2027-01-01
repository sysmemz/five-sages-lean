# Local verification record

## Repository check

The checked toolchain is Lean 4.38.0-rc2 with [Mathlib 43bfceb](https://github.com/leanprover-community/mathlib4/commit/43bfceb67f4c620c1ea865a0cbdf5c63440dec74). In a clean checkout on a supported Linux host with elan and bubblewrap, run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The expected placeholder warnings come from the 14 statements in Challenge.lean. Solution.lean has zero placeholders. The comparator input includes the named targets and the standard primitive declarations for this toolchain. The solution allowlist contains only `propext`, `Classical.choice` and `Quot.sound`.

## Recorded checks

| Check | Local result |
|---|---|
| Source layout, package lock and metadata | Passed. Nine resolved packages, official metadata loader and v0.4 schemas. |
| Lake build | Passed for Challenge and Solution. |
| Independent compilation | Each source compiled separately with only its dependencies. Both exports matched the Lake exports byte for byte. |
| Axiom audit | 16 declarations queried, including every target. All reported dependencies were within the allowlist. |
| Lean default kernel | Accepted the solution export. |
| Comparator | Accepted all 14 targets. |
| con-ron | Accepted 4731 declarations in verified mode. |

Compilation and leanexport ran on Windows. An offline Linux guest ran the pinned Lean comparator and con-ron as an unprivileged user. The Linux commands on the exported data were

```sh
lake comparator --config comparator.json --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
con-ron --jobs=2 --verified Solution.ndjson
```

The [submission verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8), [policy](https://github.com/PalomarRegistry/PalomarPolicy/tree/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f), [template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) and [metadata schemas](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e) were the references for preparation. These checks cover the local sources, formal statements and proof dependencies. They do not confer registration, verify novelty or constitute human review.

## Input and export hashes

| File | SHA-256 |
|---|---|
| `Challenge.lean` | `ae06b1380f29d36b5eb6ce28dd8178605c10e675a51cf79d76d9791bbd732146` |
| `Solution.lean` | `5da687b3332bdcefb31a65215fc06b302e422f3bd1b2372a8eba9752986881b3` |
| `comparator.json` | `c2b14b7fdb87cf56198a584954890a43be446480dac78b86ec48ef3cb0a8f489` |
| `lake-manifest.json` | `adccfe745ea03b25f2f2c5a39530ae07e7f38cc01d58e2748bfacd518d3077f3` |
| `lean-toolchain` | `a0c8c36b4fcee866fe5172fad3849687a771131d84950173a8d268e6e067b0b6` |
| `lakefile.toml` | `cca9a944359db3dce78cd8bd15d5951bed28c1443ab7192977cd5cbdb45226c1` |
| `Challenge.ndjson` | `3da399a83129184e236259e7a41932b75852e360df5cfa0c69fbab84b56fd148` |
| `Solution.ndjson` | `928576d80547d491047d8a48c3cac525fedfc070e7a47689ca406c0f8db9c55a` |

The two NDJSON files are generated artifacts and are excluded from the repository.

## Original companion

[Hexagon 2701.00109v1](https://hexagonmath.org/2701.00109v1) uses Lean 4.33.1.

The original file compiled against its pinned Mathlib revision. Its 16 axiom reports matched the deposit, and leanchecker replayed FiveSages. The short Python checks in reproduce.py also passed, including the sixteen completions and the single binary completion. The longer C census and exclusion searches were outside this run.

From the original anc directory in a fresh extraction, the corresponding commands are

```sh
lake exe cache get
lake build
lake env leanchecker FiveSages
python -B reproduce.py
```
