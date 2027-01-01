# Contributions and source history

## Project responsibility

Zhihan Wang selected the problem, requested formalization, authorized this release and accepts responsibility for maintaining the project, handling issues and coordinating corrections. The project author and maintainer fields identify this responsibility.

## Research and implementation

The [public deposit](https://hexagonmath.org/2701.00109v1) credits Wang as contributor and records no human authorship claim and no human understanding at deposit. Its public model label is GPT-6. OpenAI Codex carried out the literature search, mathematical research, proof construction, implementation, numerical or combinatorial checks and manuscript preparation for this contribution. A later Codex session prepared the Lean port, extracted the challenge, compared the statements with the source, conducted automated checks and prepared the metadata and documentation. No human mathematical verification or peer review is claimed. Inference cost and elapsed research time were not tracked.

## Source identification

* [A one-bit protocol and symmetry obstructions for five sages in a row](https://hexagonmath.org/2701.00109v1), Hexagon 2701.00109v1, deposit license HEX 1.0.
* Original file `anc/FiveSages.lean`, Lean 4.33.1, SHA-256 `67768c825adb7c4a9dc3f4ed41e515a6d2cdfdc6b73ea5a0a660199056731ecd`.
* Original source archive SHA-256 `7b73f886b29eaae30dd2ff6d8e12e0bac327b127b5f03093df00094f6ba801ae`.

The problem draws on [Khovanova and Knop, Question 12](https://arxiv.org/abs/2610.33032v1). The construction adds an answer at the writing stage. The protocol, classification and individual symmetry obstructions are from the deposited companion.

The port exposes the protocol helpers, groups the shared declarations, renames a helper whose name became a Lean keyword and uses explicit arithmetic terms for the seat bounds. The four flags and the canonical table are unchanged.

## License boundary

The maintainer authorized Apache-2.0 for this repository. The deposit's license is recorded separately. The manuscript, separate source archive, third-party libraries and build caches are not distributed in this repository. Their terms remain with their respective sources. Lean and Mathlib are dependencies.
