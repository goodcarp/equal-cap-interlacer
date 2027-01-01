import EqualCap

#print axioms EqualCap.H_series
#print axioms EqualCap.H_shape
#print axioms EqualCap.grid_lt
#print axioms EqualCap.zeros_of_signs
#print axioms EqualCap.zeros_of_signs_combination
#print axioms EqualCap.signTheorem_three
#print axioms EqualCap.oneZeroPerGap_three

/-- The smallest slice, `n = 3`, `r = 2`, `k = 3`: a hexagon. -/
example : EqualCap.OneZeroPerGap 3 (EqualCap.H 3 2 3) :=
  EqualCap.oneZeroPerGap_three (by norm_num) (by norm_num)
