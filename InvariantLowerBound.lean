import Diagonal
import BetaSep49

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial

variable {K : Type*} [Field K]

def rootChar (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) : Multiplicative (ZMod 21) →* Kˣ where
  toFun a := ζ ^ a.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    change ζ ^ (a.toAdd + b.toAdd).val = ζ ^ a.toAdd.val * ζ ^ b.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (a.toAdd.val + b.toAdd.val)

def coordChar (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) (j : Fin 4) : Group21 →* Kˣ where
  toFun g := rootChar ζ hζ (Multiplicative.ofAdd (g.toAdd j))
  map_one' := by simp [rootChar]
  map_mul' g h := by
    exact (rootChar ζ hζ).map_mul (Multiplicative.ofAdd (g.toAdd j))
      (Multiplicative.ofAdd (h.toAdd j))

def lowerCharacters (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) : Fin 5 → Group21 →* Kˣ :=
  ![coordChar ζ hζ 0 * coordChar ζ hζ 2 ^ 14,
    coordChar ζ hζ 0 * coordChar ζ hζ 3,
    coordChar ζ hζ 1 * coordChar ζ hζ 3,
    coordChar ζ hζ 1,
    coordChar ζ hζ 2 ^ 20]

def groupBasis (j : Fin 4) : Group21 := Multiplicative.ofAdd (Pi.single j 1)

theorem coordChar_basis (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) (i j : Fin 4) :
    coordChar ζ hζ i (groupBasis j) = if i = j then ζ else 1 := by
  by_cases h : i = j
  · subst i
    simp [coordChar, rootChar, groupBasis, show (1 : ZMod 21).val = 1 from rfl]
  · simp [coordChar, rootChar, groupBasis, h, Ne.symm h]

theorem coordChar_pow21 (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) (j : Fin 4) (g : Group21) :
    (coordChar ζ hζ j g : K) ^ 21 = 1 := by
  have hu : (coordChar ζ hζ j g) ^ 21 = 1 := by
    change (ζ ^ (g.toAdd j).val) ^ 21 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  simpa using congrArg (fun u : Kˣ => (u : K)) hu

def exponentVec (a : Fin 5 →₀ Nat) : Vec := ⟨a 0, a 1, a 2, a 3, a 4⟩

theorem exponentVec_nonneg (a : Fin 5 →₀ Nat) : Nonneg (exponentVec a) := by
  simp [Nonneg, exponentVec]

theorem exponentVec_length (a : Fin 5 →₀ Nat) :
    length (exponentVec a) = ((a.sum (fun _ e => e) : Nat) : Int) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [length, exponentVec, Fin.sum_univ_succ]
  omega

theorem invariant_exponent_relation (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21)
    {a : Fin 5 →₀ Nat}
    (ha : IsInvariant (diagonalRep (lowerCharacters ζ hζ)) (monomial a (1 : K))) :
    WitnessRelation (exponentVec a) := by
  have hw := (monomial_invariant_iff (lowerCharacters ζ hζ) a).mp ha
  have h₀ := hw (groupBasis 0)
  have h₁ := hw (groupBasis 1)
  have h₂ := hw (groupBasis 2)
  have h₃ := hw (groupBasis 3)
  simp [monomialValue, Fin.prod_univ_succ, lowerCharacters, coordChar_basis,
    ← pow_mul, ← pow_add] at h₀ h₁ h₂ h₃
  have hp : IsPrimitiveRoot (ζ : K) 21 := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have d₀ := (hp.pow_eq_one_iff_dvd _).mp h₀
  have d₁ := (hp.pow_eq_one_iff_dvd _).mp h₁
  have d₂ := (hp.pow_eq_one_iff_dvd _).mp h₂
  have d₃ := (hp.pow_eq_one_iff_dvd _).mp h₃
  dsimp [WitnessRelation, exponentVec]
  obtain ⟨t₀, ht₀⟩ := d₀
  obtain ⟨t₁, ht₁⟩ := d₁
  obtain ⟨t₂, ht₂⟩ := d₂
  obtain ⟨t₃, ht₃⟩ := d₃
  omega

noncomputable def witnessExponent : Fin 5 →₀ Nat :=
  Finsupp.equivFunOnFinite.symm ![20, 1, 20, 1, 7]

def lowerV : Space K 5 := fun _ => 1
def lowerW (ζ : Kˣ) : Space K 5 := ![1, (ζ : K) ^ 7, 1, 1, 1]

theorem witness_monomial_invariant (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) :
    IsInvariant (diagonalRep (lowerCharacters ζ hζ)) (monomial witnessExponent (1 : K)) := by
  apply (monomial_invariant_iff _ _).mpr
  intro g
  have h₀ := coordChar_pow21 ζ hζ 0 g
  have h₁ := coordChar_pow21 ζ hζ 1 g
  have h₂ := coordChar_pow21 ζ hζ 2 g
  have h₃ := coordChar_pow21 ζ hζ 3 g
  simp [monomialValue, witnessExponent, Fin.prod_univ_succ, lowerCharacters]
  calc
    _ = (coordChar ζ hζ 0 g : K) ^ 21 * (coordChar ζ hζ 1 g : K) ^ 21 *
      (coordChar ζ hζ 2 g : K) ^ 420 * (coordChar ζ hζ 3 g : K) ^ 21 := by ring
    _ = 1 := by
      rw [show (420 : Nat) = 21 * 20 by decide, pow_mul, h₀, h₁, h₂, h₃]
      simp

theorem witness_monomial_distinguishes (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) :
    eval (lowerV : Space K 5) (monomial witnessExponent (1 : K)) ≠
      eval (lowerW ζ) (monomial witnessExponent (1 : K)) := by
  have hp : IsPrimitiveRoot (ζ : K) 21 := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hn := hp.pow_ne_one_of_pos_of_lt (by decide : 0 < 7) (by decide : 7 < 21)
  simpa [eval_monomial_eq, monomialValue, lowerV, lowerW, witnessExponent,
    Fin.prod_univ_succ, ne_comm] using hn

theorem lower_degree_polynomials_agree [Infinite K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21)
    {p : Polynomial K 5} (hp : IsInvariant (diagonalRep (lowerCharacters ζ hζ)) p)
    (hd : p.totalDegree < 49) : eval lowerV p = eval (lowerW ζ) p := by
  classical
  rw [eval_eq', eval_eq']
  apply Finset.sum_congr rfl
  intro a ha
  have hm := invariant_monomial_of_coeff (lowerCharacters ζ hζ) hp (mem_support_iff.mp ha)
  have hr := invariant_exponent_relation ζ hζ hm
  have hl : length (exponentVec a) < 49 := by
    rw [exponentVec_length]
    have hdegree := le_totalDegree ha
    omega
  have hdiv := shorter_second_divisible ⟨hr, exponentVec_nonneg a⟩ hl
  dsimp [exponentVec] at hdiv
  have hz : 21 ∣ 7 * a 1 := by omega
  have hroot : IsPrimitiveRoot (ζ : K) 21 := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have heq : (ζ : K) ^ (7 * a 1) = 1 := (hroot.pow_eq_one_iff_dvd _).mpr hz
  simp [lowerV, lowerW, Fin.prod_univ_succ, ← pow_mul, heq]

/-- A concrete five-dimensional representation rules out EVERY bound below 49. -/
theorem explicit_lower_bound [Infinite K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21)
    {d : Nat} (hd : DegreeBound (diagonalRep (lowerCharacters ζ hζ)) d) : 49 ≤ d := by
  by_contra h
  have hdist : Distinguishable (diagonalRep (lowerCharacters ζ hζ)) lowerV (lowerW ζ) :=
    ⟨monomial witnessExponent 1, witness_monomial_invariant ζ hζ,
      witness_monomial_distinguishes ζ hζ⟩
  obtain ⟨p, hp, hdeg, hneq⟩ := hd lowerV (lowerW ζ) hdist
  exact hneq (lower_degree_polynomials_agree ζ hζ hp (by omega))

theorem global_degree_bound_ge_49 [IsAlgClosed K] [NeZero (21 : K)]
    {d : Nat} (hd : GlobalDegreeBound K d) : 49 ≤ d := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_21 (K := K)
  let u : Kˣ := (hζ.isUnit (by decide)).unit
  have hu : IsPrimitiveRoot u 21 := IsPrimitiveRoot.coe_units_iff.mp (by
    simpa [u] using hζ)
  exact explicit_lower_bound u hu (hd 5 _)

end BetaSep49.InvariantTheory
