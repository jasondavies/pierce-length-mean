module

public import PierceLengthMean.PotentialW
public import PierceLengthMean.PotentialR

/-!
# Weighted sums over digit strings

This module only aggregates the two potential-function developments:
`PierceLengthMean.PotentialW` (the first-crossing weights `wt` and the moment bound `sum_wt_le`
of Lemma 8) and `PierceLengthMean.PotentialR` (the capped weights `wtR` and the bounds
`sum_wtR_le`, `E_le`, `long_sum_le`, `total_sum_eq` used in Proposition 10).
-/

@[expose] public section
