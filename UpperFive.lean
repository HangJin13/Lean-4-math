import InvariantLowerBound
import Laurent

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial
variable {K : Type*} [Field K]

noncomputable def naturalExponent (a : Vec) : Fin 5 →₀ Nat :=
  Finsupp.equivFunOnFinite.symm ![a.x₁.toNat, a.x₂.toNat, a.x₃.toNat, a.x₄.toNat, a.x₅.toNat]

theorem exponentVec_naturalExponent {a : Vec} (ha : Nonneg a) :
    exponentVec (naturalExponent a) = a := by
  dsimp [Nonneg] at ha
  apply vec_ext <;> simp [exponentVec, naturalExponent, Int.toNat_of_nonneg, ha]

theorem laurent_exponent_coe (v : Fin 5 → Kˣ) (a : Fin 5 →₀ Nat) :
    (↑(laurent v (exponentVec a)) : K) = monomialValue (fun i => (v i : K)) a := by
  simp [laurent, exponentVec, monomialValue, Fin.prod_univ_succ, mul_assoc]

theorem naturalExponent_degree_le {a : Vec} (ha : Nonneg a) (hl : length a ≤ 49) :
    (monomial (naturalExponent a) (1 : K)).totalDegree ≤ 49 := by
  rw [totalDegree_monomial _ one_ne_zero]
  have hh := exponentVec_length (naturalExponent a)
  rw [exponentVec_naturalExponent ha] at hh
  omega

theorem group21_pow (g : Group21) : g ^ (21 : Nat) = 1 := by
  change (21 : Nat) • g.toAdd = 0
  ext i
  change (21 : Nat) • (g.toAdd i) = 0
  rw [nsmul_eq_mul]
  change (21 : ZMod 21) * g.toAdd i = 0
  rw [show (21 : ZMod 21) = 0 from rfl, zero_mul]

theorem character_pow21 (χ : Group21 →* Kˣ) (g : Group21) : χ g ^ (21 : Nat) = 1 := by
  rw [← map_pow, group21_pow, map_one]

def diagonalLattice (χ : Fin 5 → Group21 →* Kˣ) : RelationLattice :=
  characterLattice (fun g i => χ i g) (fun g i => character_pow21 (χ i) g)

theorem monomial_invariant_iff_relation (χ : Fin 5 → Group21 →* Kˣ)
    (a : Fin 5 →₀ Nat) :
    IsInvariant (diagonalRep χ) (monomial a (1 : K)) ↔
      (diagonalLattice χ).holds (exponentVec a) := by
  rw [monomial_invariant_iff]
  change (∀ g, _) ↔ (∀ g, _)
  apply forall_congr'
  intro g
  rw [← laurent_exponent_coe]
  constructor
  · intro h; exact Units.ext h
  · intro h
    simpa using congrArg (fun u : Kˣ => (u : K)) h

noncomputable def unitPoint (v : Space K 5) : Fin 5 → Kˣ := by
  classical
  exact fun i => if h : v i = 0 then 1 else Units.mk0 (v i) h

noncomputable def supportMask (v : Space K 5) : Mask := by
  classical
  exact fun i => decide (v i ≠ 0)

theorem unitPoint_coe {v : Space K 5} {i : Fin 5} (h : v i ≠ 0) :
    (unitPoint v i : K) = v i := by
  simp [unitPoint, h]

theorem monomialValue_unitPoint (v : Space K 5) (a : Fin 5 →₀ Nat)
    (h : ∀ i, v i = 0 → a i = 0) :
    monomialValue (fun i => (unitPoint v i : K)) a = monomialValue v a := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hv : v i = 0
  · simp [h i hv]
  · dsimp only
    rw [unitPoint_coe hv]

theorem supported_exponent (v : Space K 5) (a : Fin 5 →₀ Nat)
    (h : ∀ i, v i = 0 → a i = 0) :
    project (supportMask v) (exponentVec a) = exponentVec a := by
  apply vec_ext <;> simp only [project, supportMask, decide_eq_true_eq, exponentVec] <;>
    split <;> simp_all

theorem exponent_supported_of_project (v : Space K 5) {a : Vec}
    (h : project (supportMask v) a = a) :
    ∀ i, v i = 0 → naturalExponent a i = 0 := by
  intro i hi
  have h₁ := congrArg Vec.x₁ h
  have h₂ := congrArg Vec.x₂ h
  have h₃ := congrArg Vec.x₃ h
  have h₄ := congrArg Vec.x₄ h
  have h₅ := congrArg Vec.x₅ h
  clear h
  fin_cases i <;> simp_all [project, supportMask, naturalExponent]

theorem monomialValue_zero (v : Space K 5) (a : Fin 5 →₀ Nat)
    (h : ∃ i, v i = 0 ∧ a i ≠ 0) : monomialValue v a = 0 := by
  obtain ⟨i, hi, hai⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hai])

theorem same_support_of_low_agreement (χ : Fin 5 → Group21 →* Kˣ)
    (v w : Space K 5)
    (h : ∀ p : Polynomial K 5, IsInvariant (diagonalRep χ) p → p.totalDegree ≤ 49 →
      eval v p = eval w p) : ∀ i, v i = 0 ↔ w i = 0 := by
  intro i
  have hinv : IsInvariant (diagonalRep χ) ((X i : Polynomial K 5) ^ 21) := by
    intro g x
    simp only [map_pow, eval_X]
    change ((χ i g : K) * x i) ^ 21 = x i ^ 21
    rw [mul_pow]
    have hp := congrArg (fun u : Kˣ => (u : K)) (character_pow21 (χ i) g)
    have hp' : (χ i g : K) ^ (21 : Nat) = 1 := by simpa using hp
    rw [hp', one_mul]
  have heq := h ((X i) ^ 21) hinv (by rw [totalDegree_X_pow]; decide)
  simp only [map_pow, eval_X] at heq
  constructor <;> intro hz
  · have hw : w i ^ 21 = 0 := by rw [← heq, hz]; simp
    exact (pow_eq_zero hw)
  · have hv : v i ^ 21 = 0 := by rw [heq, hz]; simp
    exact (pow_eq_zero hv)

theorem degreeBound_diagonal_five [Infinite K] (χ : Fin 5 → Group21 →* Kˣ) :
    DegreeBound (diagonalRep χ) 49 := by
  apply (degreeBound_iff_agreement _ _).mpr
  intro v w heq p hp
  have hsupport := same_support_of_low_agreement χ v w heq
  apply invariant_eval_eq_of_monomials χ v w ?_ hp
  intro a ha
  by_cases hs : ∀ i, v i = 0 → a i = 0
  · have hsw : ∀ i, w i = 0 → a i = 0 := fun i hi => hs i ((hsupport i).mpr hi)
    have he := laurent_eq_of_supported_degree49 (diagonalLattice χ)
      (supportMask v) (unitPoint v) (unitPoint w) ?_
      ((monomial_invariant_iff_relation χ a).mp ha) (supported_exponent v a hs)
    · have hc := congrArg (fun u : Kˣ => (u : K)) he
      simpa only [laurent_exponent_coe, monomialValue_unitPoint v a hs,
        monomialValue_unitPoint w a hsw] using hc
    · intro b hb hbs hbl
      have hvb := exponent_supported_of_project v hbs
      have hwb : ∀ i, w i = 0 → naturalExponent b i = 0 :=
        fun i hi => hvb i ((hsupport i).mpr hi)
      have hbinv : IsInvariant (diagonalRep χ) (monomial (naturalExponent b) (1 : K)) := by
        apply (monomial_invariant_iff_relation χ _).mpr
        rw [exponentVec_naturalExponent hb.2]
        exact hb.1
      have hev := heq _ hbinv (naturalExponent_degree_le hb.2 hbl)
      apply Units.ext
      rw [← exponentVec_naturalExponent hb.2, laurent_exponent_coe, laurent_exponent_coe,
        monomialValue_unitPoint v _ hvb, monomialValue_unitPoint w _ hwb]
      simpa only [eval_monomial_eq, one_mul] using hev
  · push_neg at hs
    have hsw : ∃ i, w i = 0 ∧ a i ≠ 0 := by
      obtain ⟨i, hi, hai⟩ := hs
      exact ⟨i, (hsupport i).mp hi, hai⟩
    rw [monomialValue_zero v a hs, monomialValue_zero w a hsw]

end BetaSep49.InvariantTheory
