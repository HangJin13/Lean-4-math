import InvariantDefinitions

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial

variable {K : Type*} [Field K] {n : Nat}

/-- Coordinatewise diagonal scaling. -/
def diagonalMap (t : Fin n → K) : Space K n →ₗ[K] Space K n where
  toFun v i := t i * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

def diagonalRep (χ : Fin n → Group21 →* Kˣ) : Rep K n where
  toFun g := diagonalMap (fun i => (χ i g : K))
  map_one' := by ext v i; simp [diagonalMap]
  map_mul' g h := by ext v i; simp [diagonalMap, mul_assoc]

def monomialValue (v : Space K n) (a : Fin n →₀ Nat) : K := ∏ i, v i ^ a i

theorem eval_monomial_eq (v : Space K n) (a : Fin n →₀ Nat) (c : K) :
    eval v (monomial a c) = c * monomialValue v a := by
  simp [eval_monomial, monomialValue, Finsupp.prod_pow]

theorem monomialValue_mul (v w : Space K n) (a : Fin n →₀ Nat) :
    monomialValue (fun i => v i * w i) a = monomialValue v a * monomialValue w a := by
  simp [monomialValue, mul_pow, Finset.prod_mul_distrib]

/-- Polynomial obtained by scaling each variable by t_i. -/
noncomputable def twist (t : Space K n) (p : Polynomial K n) : Polynomial K n :=
  ∑ a ∈ p.support, monomial a (p.coeff a * monomialValue t a)

theorem coeff_twist (t : Space K n) (p : Polynomial K n) (a : Fin n →₀ Nat) :
    (twist t p).coeff a = p.coeff a * monomialValue t a := by
  classical
  simp only [twist, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have hz : p.coeff a = 0 := not_mem_support_iff.mp h
    simp [hz]

theorem eval_twist (t v : Space K n) (p : Polynomial K n) :
    eval v (twist t p) = eval (diagonalMap t v) p := by
  classical
  rw [twist, map_sum]
  simp only [eval_monomial_eq]
  rw [eval_eq']
  apply Finset.sum_congr rfl
  intro a ha
  dsimp [monomialValue, diagonalMap]
  simp [mul_pow, Finset.prod_mul_distrib, mul_assoc]

/-- Diagonal invariance forces every nonzero coefficient to have trivial weight. -/
theorem invariant_coeff_weight [Infinite K] (χ : Fin n → Group21 →* Kˣ)
    {p : Polynomial K n} (hp : IsInvariant (diagonalRep χ) p)
    {a : Fin n →₀ Nat} (ha : p.coeff a ≠ 0) (g : Group21) :
    monomialValue (fun i => (χ i g : K)) a = 1 := by
  have he : twist (fun i => (χ i g : K)) p = p := by
    apply MvPolynomial.funext
    intro v
    rw [eval_twist]
    exact hp g v
  have hc := congrArg (fun q : Polynomial K n => q.coeff a) he
  dsimp only at hc
  rw [coeff_twist] at hc
  exact (mul_eq_left₀ ha).mp hc

theorem monomial_invariant_iff (χ : Fin n → Group21 →* Kˣ) (a : Fin n →₀ Nat) :
    IsInvariant (diagonalRep χ) (monomial a (1 : K)) ↔
      ∀ g, monomialValue (fun i => (χ i g : K)) a = 1 := by
  constructor
  · intro h g
    have hh := h g (fun _ => 1)
    simpa [diagonalRep, diagonalMap, eval_monomial_eq, monomialValue] using hh
  · intro h g v
    change eval (diagonalMap (fun i => (χ i g : K)) v) _ = _
    simp only [eval_monomial_eq, one_mul]
    change monomialValue (fun i => (χ i g : K) * v i) a = _
    rw [monomialValue_mul, h g, one_mul]

theorem invariant_monomial_of_coeff [Infinite K] (χ : Fin n → Group21 →* Kˣ)
    {p : Polynomial K n} (hp : IsInvariant (diagonalRep χ) p)
    {a : Fin n →₀ Nat} (ha : p.coeff a ≠ 0) :
    IsInvariant (diagonalRep χ) (monomial a (1 : K)) :=
  (monomial_invariant_iff χ a).mpr (invariant_coeff_weight χ hp ha)

/-- For diagonal actions, it is enough to compare invariant monomials. -/
theorem invariant_eval_eq_of_monomials [Infinite K] (χ : Fin n → Group21 →* Kˣ)
    (v w : Space K n)
    (h : ∀ a : Fin n →₀ Nat, IsInvariant (diagonalRep χ) (monomial a (1 : K)) →
      monomialValue v a = monomialValue w a)
    {p : Polynomial K n} (hp : IsInvariant (diagonalRep χ) p) : eval v p = eval w p := by
  classical
  simp only [eval_eq']
  apply Finset.sum_congr rfl
  intro a ha
  have he := h a (invariant_monomial_of_coeff χ hp (mem_support_iff.mp ha))
  exact congrArg (fun z => p.coeff a * z) he

end BetaSep49.InvariantTheory
