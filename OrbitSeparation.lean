import CoordinateTransport

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial
variable {K : Type*} [Field K] {n : Nat}

 theorem sameOrbit_symm {ρ : Rep K n} {v w : Space K n} (h : SameOrbit ρ v w) :
    SameOrbit ρ w v := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  change (ρ g⁻¹ * ρ g) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

 theorem distinguishable_of_not_sameOrbit (ρ : Rep K n) (v w : Space K n)
    (h : ¬ SameOrbit ρ v w) : Distinguishable ρ v w := by
  classical
  have hneq (g : Group21) : ∃ i, v i ≠ ρ g w i := by
    by_contra hn
    push_neg at hn
    exact h (sameOrbit_symm ⟨g, (funext hn).symm⟩)
  choose i hi using hneq
  let r (g : Group21) : Polynomial K n :=
    C ((v (i g) - ρ g w (i g))⁻¹) * (X (i g) - C (ρ g w (i g)))
  let q : Polynomial K n := 1 - ∏ g, r g
  have hrv (g : Group21) : eval v (r g) = 1 := by
    simp [r, sub_ne_zero.mpr (hi g)]
  have hqv : eval v q = 0 := by
    simp [q, hrv]
  have hqw (g : Group21) : eval (ρ g w) q = 1 := by
    have hz : (∏ a : Group21, eval (ρ g w) (r a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ g) (by simp [r])
    simp only [q, map_sub, map_one, map_prod, hz, sub_zero]
  let p : Polynomial K n := ∏ g : Group21, pullPolynomial (ρ g) q
  have hep (x : Space K n) : eval x p = ∏ g : Group21, eval (ρ g x) q := by
    simp only [p, map_prod, eval_pullPolynomial]
  refine ⟨p, ?_, ?_⟩
  · intro g x
    rw [hep, hep]
    apply Fintype.prod_equiv (Equiv.mulRight g)
    intro a
    change eval (ρ a (ρ g x)) q = eval (ρ (a * g) x) q
    rw [map_mul]
    rfl
  · rw [hep, hep]
    have hz : (∏ g : Group21, eval (ρ g v) q) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using hqv)
    rw [hz]
    simp only [hqw, Finset.prod_const_one, ne_eq, zero_ne_one, not_false_eq_true]

 theorem sameOrbit_of_invariant_agreement (ρ : Rep K n) (v w : Space K n)
    (h : ∀ p : Polynomial K n, IsInvariant ρ p → eval v p = eval w p) : SameOrbit ρ v w := by
  by_contra hn
  obtain ⟨p, hp, hneq⟩ := distinguishable_of_not_sameOrbit ρ v w hn
  exact hneq (h p hp)

end BetaSep49.InvariantTheory

