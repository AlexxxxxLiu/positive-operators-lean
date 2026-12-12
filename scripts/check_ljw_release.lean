import PositiveInvariantSubspace.LJW

/-! This check deliberately requires the final existence declarations.
It cannot pass on a draft containing just target propositions.
The aggregate imports both written terminal proof bodies. -/
open PositiveInvariantSubspace.LJW

#check (common_graded_powers : CommonGradedPowersTarget)
#check (common_formal_series : CommonFormalSeriesTarget)
#print axioms common_graded_powers
#print axioms common_formal_series
