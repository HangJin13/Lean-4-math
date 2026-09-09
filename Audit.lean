import Results

-- All outputs are obtained from Lean's environment, not a handwritten axiom list.
#print axioms BetaSep49.groupAtom_length_le_49
#print axioms BetaSep49.witnessFamily_groupAtom
#print axioms BetaSep49.relation_generated_le_49
#print axioms BetaSep49.InvariantTheory.global_degree_bound_ge_49
#print axioms BetaSep49.InvariantTheory.degreeBound_diagonal_five
#print axioms BetaSep49.InvariantTheory.exists_diagonal_coordinates
#print axioms BetaSep49.InvariantTheory.pullPolynomial_degree
#print axioms BetaSep49.InvariantTheory.degreeBound_of_linearEquiv
#print axioms BetaSep49.InvariantTheory.linear_equations_five_helly
#print axioms BetaSep49.InvariantTheory.linear_equations_mod21_five_helly
#print axioms BetaSep49.InvariantTheory.character_constraints_five_helly
#print axioms BetaSep49.InvariantTheory.distinguishable_of_not_sameOrbit
#print axioms BetaSep49.InvariantTheory.diagonal_orbit_five_helly
#print axioms BetaSep49.InvariantTheory.global_degree_bound_49
#print axioms BetaSep49.InvariantTheory.separatingNoetherNumber_49
#print axioms BetaSep49.InvariantTheory.betaSep_eq_49

-- Inspect every assumption of the final results.
#check @BetaSep49.InvariantTheory.global_degree_bound_49
#check @BetaSep49.InvariantTheory.separatingNoetherNumber_49
#check @BetaSep49.InvariantTheory.betaSep_eq_49

-- Typecheck the original answer with only the original field assumptions.
example (K : Type*) [Field K] [IsAlgClosed K] [NeZero (21 : K)] :
    BetaSep49.InvariantTheory.betaSep K = (49 : ℕ∞) :=
  BetaSep49.InvariantTheory.betaSep_eq_49
