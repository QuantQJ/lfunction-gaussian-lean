import LGauss

/-! Axiom check for the main theorems of `LGauss`. -/

-- T1
#print axioms LGauss.gaussian_explicit_formula
#print axioms LGauss.summable_zero_sum
#print axioms LGauss.summable_primePowerSum
#print axioms LGauss.integrable_archTerm
-- T1'
#print axioms LGauss.zeros_stripFamily
#print axioms LGauss.GRH_iff_im_eq_zero
-- T2
#print axioms LGauss.GRH_iff_arithSide_nonneg
-- T3
#print axioms LGauss.twoPoint_of_GRH
#print axioms LGauss.GRH_of_twoPoint
#print axioms LGauss.GRH_iff_twoPoint
-- T4
#print axioms LGauss.GRH_iff_arithSide_bound
#print axioms LGauss.norm_archTerm_le
#print axioms LGauss.GRH_iff_primePowerSum_bound
#print axioms LGauss.GRH_iff_primeSum_bound
-- T5
#print axioms LGauss.zeta_gaussian_explicit_formula
#print axioms LGauss.χ₅_isPrimitive
#print axioms LGauss.χ₅_even
#print axioms LGauss.zerosK_stripFamily
#print axioms LGauss.gaussian_explicit_formula_K
#print axioms LGauss.RHzetaL5_iff_arithSideK_nonneg
#print axioms LGauss.twoPoint_of_RHzetaL5
#print axioms LGauss.RHzetaL5_of_twoPoint
#print axioms LGauss.RHzetaL5_iff_twoPoint
#print axioms LGauss.RHzetaL5_iff_arithSideK_bound
#print axioms LGauss.RHzetaL5_iff_pole_primeSumK_bound
