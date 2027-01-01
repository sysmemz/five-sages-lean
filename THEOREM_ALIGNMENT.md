# Correspondence with the paper

The rows follow [the comparator configuration](comparator.json). Descriptions refer to the named sections and results of [Hexagon 2701.00109v1](https://hexagonmath.org/2701.00109v1). Each link goes to the proof in this version.

| Declaration | Paper result | Exact scope |
|---|---|---|
| [OneBit.ternary](Solution.lean#L226) | Choosing which end to test | The explicit ternary rule decodes from the ordinary view and bag alone. |
| [OneBit.lower](Solution.lean#L289) | The question, lower bound | At least three symbols even with seat-labelled writing and decoding. |
| [OneBit.optimum](Solution.lean#L309) | The question, one-bit theorem | Existence and optimality in the specified Boolean model. |
| [OneBit.no_transposition](Solution.lean#L396) | Symmetries without seat information, swap lemma | No exchange of two names with an involutive symbol map under Labelled. |
| [OneBit.no_three_cycle](Solution.lean#L470) | Symmetries without seat information | No three-cycle law under Labelled. |
| [OneBit.no_four_fixed](Solution.lean#L486) | Symmetries without seat information | No four-cycle preserving all symbols under Forgets. |
| [OneBit.no_five_cycle](Solution.lean#L494) | Symmetries without seat information | No five-cycle law under Forgets. |
| [OneBit.no_reflected_swap](Solution.lean#L529) | Symmetries without seat information | Reversal with a single swap and unchanged symbols is obstructed. |
| [OneBit.no_reflected_double](Solution.lean#L536) | Symmetries without seat information | Reversal with two disjoint swaps and unchanged symbols is obstructed. |
| [OneBit.Marked.classification](Solution.lean#L840) | The sixteen completions, admissibility | Both reading conventions give exactly the slotwise admissible tables. |
| [OneBit.Marked.exactly_sixteen](Solution.lean#L881) | The sixteen completions, count | An explicit equivalence with four independent Boolean choices. |
| [OneBit.Marked.each_view_varies](Solution.lean#L906) | The sixteen completions, interior seats | First and last interior outputs differ for every interior view. |
| [OneBit.Marked.unique_binary](Solution.lean#L912) | The sixteen completions, binary case | Only the canonical winning table needs at most two outputs per view. |
| [OneBit.Marked.no_fixed_question](Solution.lean#L940) | The sixteen completions, fixed question | No one Boolean function of the interior seat works for every neighbour pair. |

## Observation model

Names and seats use `Fin 5`. A row is a function from seats to names, subject to a bijectivity hypothesis. The value 5 stands for a missing neighbour. The bag is a symbol-count function. For the construction the hint is false outside player 4 and at the ends. At an interior seat with ordinary neighbours whose names sum to 3, the question tests whether the right neighbour is at the right end. Otherwise it tests the left end.

`Decodes` compares two arbitrary rows and potentially different observers with the same view and bag. Neither the bit nor the seat is required at decoding. `Labelled` permits the seat at both stages and compares the same seat. A lower bound in that more informative setting also applies to the construction. `Forgets` allows seat-dependent writing and compares possibly different observers.

## Tables and symmetries

The marked table has 44 valid slots, eight at the ends and 36 for twelve ordered interior views. The allowed alternatives lie at zero-based slots 15, 21, 30 and 36. The equivalence with four flags gives sixteen tables. `Binary` bounds the number of output values at each view separately. A single fixed Boolean question about the seat imposes a different constraint. None works for the four fixed ordinary rules.

The six negative symmetry targets specify the cycle, symbol action and decoding model in their types. For instance, `no_four_fixed` fixes all symbols. The manuscript's larger case enumeration is outside this list.
