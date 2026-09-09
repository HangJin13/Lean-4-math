import RepresentationDecomposition

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial
variable {K : Type*} [Field K] {n m : Nat}

noncomputable def coordinatePolynomial (L : Space K n →ₗ[K] Space K m) (i : Fin m) :
    Polynomial K n := ∑ j, C (L (Pi.single j 1) i) * X j

 theorem eval_coordinatePolynomial (L : Space K n →ₗ[K] Space K m)
    (i : Fin m) (v : Space K n) : eval v (coordinatePolynomial L i) = L v i := by
  classical
  simp only [coordinatePolynomial, map_sum, map_mul, eval_C, eval_X]
  have hv : v = ∑ j, v j • (Pi.single j (1 : K) : Space K n) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp [mul_comm]

 theorem coordinatePolynomial_degree (L : Space K n →ₗ[K] Space K m) (i : Fin m) :
    (coordinatePolynomial L i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact (totalDegree_mul _ _).trans (by simp)

noncomputable def pullPolynomial (L : Space K n →ₗ[K] Space K m) (p : Polynomial K m) :
    Polynomial K n := ∑ a ∈ p.support, C (p.coeff a) * ∏ i, coordinatePolynomial L i ^ a i

 theorem eval_pullPolynomial (L : Space K n →ₗ[K] Space K m)
    (p : Polynomial K m) (v : Space K n) : eval v (pullPolynomial L p) = eval (L v) p := by
  classical
  rw [pullPolynomial]
  simp only [map_sum, map_mul, eval_C, map_prod, map_pow, eval_coordinatePolynomial]
  rw [eval_eq']

 theorem pullPolynomial_degree (L : Space K n →ₗ[K] Space K m) (p : Polynomial K m) :
    (pullPolynomial L p).totalDegree ≤ p.totalDegree := by
  classical
  apply totalDegree_finsetSum_le
  intro a ha
  calc
    _ ≤ (C (p.coeff a) : Polynomial K n).totalDegree +
        (∏ i, coordinatePolynomial L i ^ a i).totalDegree := totalDegree_mul _ _
    _ = (∏ i, coordinatePolynomial L i ^ a i).totalDegree := by rw [totalDegree_C, zero_add]
    _ ≤ ∑ i, (coordinatePolynomial L i ^ a i).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ i, a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (coordinatePolynomial_degree L i))
    _ = a.sum (fun _ e => e) := by simp [Finsupp.sum_fintype]
    _ ≤ p.totalDegree := le_totalDegree ha

 theorem invariant_pullPolynomial {ρ : Rep K n} {τ : Rep K m}
    (L : Space K n →ₗ[K] Space K m) (hL : ∀ g v, L (ρ g v) = τ g (L v))
    {p : Polynomial K m} (hp : IsInvariant τ p) : IsInvariant ρ (pullPolynomial L p) := by
  intro g v
  rw [eval_pullPolynomial, eval_pullPolynomial, hL, hp]

 theorem degreeBound_of_linearEquiv {ρ : Rep K n} {τ : Rep K m}
    (e : Space K n ≃ₗ[K] Space K m) (he : ∀ g v, e (ρ g v) = τ g (e v))
    {d : Nat} (hd : DegreeBound τ d) : DegreeBound ρ d := by
  intro v w hvw
  have hes : ∀ g x, e.symm (τ g x) = ρ g (e.symm x) := by
    intro g x
    apply e.injective
    simp only [e.apply_symm_apply, he]
  obtain ⟨p, hp, hneq⟩ := hvw
  have hdist : Distinguishable τ (e v) (e w) := by
    refine ⟨pullPolynomial e.symm.toLinearMap p, invariant_pullPolynomial _ hes hp, ?_⟩
    simpa only [eval_pullPolynomial, LinearEquiv.coe_coe, e.symm_apply_apply] using hneq
  obtain ⟨q, hq, hqd, hqneq⟩ := hd (e v) (e w) hdist
  refine ⟨pullPolynomial e.toLinearMap q, invariant_pullPolynomial _ he hq,
    (pullPolynomial_degree _ _).trans hqd, ?_⟩
  simpa only [eval_pullPolynomial, LinearEquiv.coe_coe] using hqneq

 theorem degreeBound_all_five [IsAlgClosed K] [NeZero (21 : K)] (ρ : Rep K 5) :
    DegreeBound ρ 49 := by
  obtain ⟨e, χ, he⟩ := exists_diagonal_coordinates ρ
  exact degreeBound_of_linearEquiv e he (degreeBound_diagonal_five χ)

end BetaSep49.InvariantTheory

