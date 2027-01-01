# A one-bit protocol and symmetry obstructions for five sages in a row

Each of five named players sees the immediate neighbours in a row and writes one symbol. Everyone hears only the multiplicity of each symbol. Player 4 can ask one yes/no question before writing. The choice of question depends on the neighbours. All five can then reconstruct the row, even if player 4 forgets the answer.

Three symbols are optimal. Fixing the four ordinary writers gives exactly sixteen winning tables for player 4, with a unique binary completion. The proof also rules out several specific symmetries.

**Scope.** This does not resolve the original question without seat information. The full stabilizer argument, transitive census and entropy calculation use separate reasoning and computations beyond these Lean targets.

[Paper and original companion](https://hexagonmath.org/2701.00109v1) · [Theorem map](THEOREM_ALIGNMENT.md) · [Verification](VERIFICATION.md) · [Contributions](PROVENANCE.md)

## Build

Use elan with the committed toolchain and dependency manifest.

```sh
lake exe cache get
lake build
```

The two libraries build independently. [Challenge.lean](Challenge.lean) declares 14 target statements with one deliberate placeholder per target. [Solution.lean](Solution.lean) contains the definitions and proofs with zero placeholders. The root [comparator.json](comparator.json) names the targets. [formalization.yaml](formalization.yaml) records scope, sources, automation and maintenance.

## Responsibility and license

Zhihan Wang initiated the work and is responsible for maintenance. OpenAI Codex (GPT-6) developed the mathematics and the Lean code for this contribution and performed the automated checks. No human proof or mathematical review is claimed. The repository is released under [Apache-2.0](LICENSE). External dependencies and the paper retain their respective terms.

These are locally checked materials for possible Palomar review. No Palomar review or registration is claimed.
