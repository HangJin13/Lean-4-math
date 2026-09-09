import GlobalUpper

/-! End-to-end separating Noether number computation for C21^4. -/
namespace BetaSep49.InvariantTheory

variable {K : Type*} [Field K] [IsAlgClosed K] [NeZero (21 : K)]

/-- The lower bound for the actual invariant, without a zero-sum characterization premise. -/
theorem betaSep_ge_49 : (49 : ℕ∞) ≤ betaSep K := by
  apply le_sInf
  rintro _ ⟨d, hd, rfl⟩
  exact WithTop.coe_le_coe.mpr (global_degree_bound_ge_49 hd)

/-- Compatibility lemma: the unconditional upper bound is proved in GlobalUpper.lean. -/
theorem betaSep_eq_49_of_global_upper (upper : GlobalDegreeBound K 49) :
    betaSep K = (49 : ℕ∞) := by
  exact betaSep_eq_of_least ⟨upper, fun _ h => global_degree_bound_ge_49 h⟩

/-- The exact least universal separating degree, under precisely the field assumptions. -/
theorem separatingNoetherNumber_49 : IsSeparatingNoetherNumber K 49 :=
  ⟨global_degree_bound_49, fun _ h => global_degree_bound_ge_49 h⟩

/-- Final answer to the original problem: no assumed invariant-theoretic bridge or upper bound. -/
theorem betaSep_eq_49 : betaSep K = (49 : ℕ∞) :=
  betaSep_eq_of_least separatingNoetherNumber_49

end BetaSep49.InvariantTheory

