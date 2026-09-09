import UpperFive
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

namespace BetaSep49.InvariantTheory
variable {K : Type*} [Field K] [IsAlgClosed K] [NeZero (21 : K)] {n : Nat}

omit [IsAlgClosed K] in
theorem representation_semisimple (ρ : Rep K n) (g : Group21) :
    Module.End.IsSemisimple (ρ g) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := _root_.Polynomial.X ^ 21 - _root_.Polynomial.C (1 : K))
  · exact (_root_.Polynomial.separable_X_pow_sub_C (1 : K)
      (NeZero.ne (21 : K)) one_ne_zero).squarefree
  · simp only [map_sub, map_pow, _root_.Polynomial.aeval_X, _root_.Polynomial.aeval_C, map_one]
    rw [← map_pow ρ, group21_pow, map_one, sub_self]

/-- Under the original field assumptions, simultaneous eigenspaces span every representation. -/
theorem simultaneous_eigenspaces_span (ρ : Rep K n) :
    (⨆ χ : Group21 → K, ⨅ g : Group21, Module.End.eigenspace (ρ g) (χ g)) = ⊤ := by
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun g => ρ g) (fun g h _ => ?_) (fun g => Module.End.iSup_maxGenEigenspace_eq_top (ρ g))
  · simpa only [(representation_semisimple ρ _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using h
  · change ρ g * ρ h = ρ h * ρ g
    rw [← map_mul, ← map_mul, mul_comm g h]

theorem exists_eigenbasis (ρ : Rep K n) :
    ∃ b : Basis (Fin n) K (Space K n), ∀ i, ∃ χ : Group21 → K,
      ∀ g, ρ g (b i) = χ g • b i := by
  classical
  let S : Set (Space K n) := {v | v ≠ 0 ∧ ∃ χ : Group21 → K, ∀ g, ρ g v = χ g • v}
  have hs : ⊤ ≤ Submodule.span K S := by
    rw [← simultaneous_eigenspaces_span ρ]
    apply iSup_le
    intro χ v hv
    by_cases hz : v = 0
    · subst v; exact Submodule.zero_mem _
    · apply Submodule.subset_span
      refine ⟨hz, χ, ?_⟩
      intro g
      exact (Module.End.mem_eigenspace_iff).mp (((Submodule.mem_iInf _).mp hv) g)
  let b := Basis.ofSpan hs
  let e := b.indexEquiv (Pi.basisFun K (Fin n))
  refine ⟨b.reindex e, ?_⟩
  intro i
  have hi : b (e.symm i) ∈ S := Basis.ofSpan_subset hs ⟨e.symm i, rfl⟩
  simpa only [Basis.reindex_apply] using hi.2

omit [IsAlgClosed K] [NeZero (21 : K)] in
theorem eigenvalues_form_character (ρ : Rep K n) {v : Space K n} (hv : v ≠ 0)
    (χ : Group21 → K) (hχ : ∀ g, ρ g v = χ g • v) :
    ∃ ψ : Group21 →* Kˣ, ∀ g, (ψ g : K) = χ g := by
  have h1 : χ 1 = 1 := by
    apply smul_left_injective K hv
    simpa using (hχ 1).symm
  have hmul (g h : Group21) : χ (g * h) = χ g * χ h := by
    apply smul_left_injective K hv
    change χ (g * h) • v = (χ g * χ h) • v
    rw [← hχ (g * h), map_mul]
    change ρ g (ρ h v) = _
    rw [hχ h, map_smul, hχ g, smul_smul, mul_comm (χ h) (χ g)]
  have hn (g : Group21) : χ g ≠ 0 := by
    intro hz
    have hh := hmul g g⁻¹
    simp [hz, h1] at hh
  refine ⟨{ toFun := fun g => Units.mk0 (χ g) (hn g)
            map_one' := by apply Units.ext; simpa using h1
            map_mul' := fun g h => by apply Units.ext; simpa using hmul g h }, ?_⟩
  intro g
  rfl

/-- An actual eigenbasis with group characters, not a diagonalization assumption. -/
theorem exists_character_basis (ρ : Rep K n) :
    ∃ (b : Basis (Fin n) K (Space K n)) (χ : Fin n → Group21 →* Kˣ),
      ∀ g i, ρ g (b i) = (χ i g : K) • b i := by
  classical
  obtain ⟨b, hb⟩ := exists_eigenbasis ρ
  choose χ hχ using hb
  have hh (i : Fin n) := eigenvalues_form_character ρ (b.ne_zero i) (χ i) (hχ i)
  choose ψ hψ using hh
  exact ⟨b, ψ, fun g i => by rw [hψ i g]; exact hχ i g⟩

/-- Every representation is linearly equivalent to an explicitly diagonal one. -/
theorem exists_diagonal_coordinates (ρ : Rep K n) :
    ∃ (e : Space K n ≃ₗ[K] Space K n) (χ : Fin n → Group21 →* Kˣ),
      ∀ g v, e (ρ g v) = diagonalRep χ g (e v) := by
  classical
  obtain ⟨b, χ, hχ⟩ := exists_character_basis ρ
  refine ⟨b.equivFun, χ, ?_⟩
  intro g v
  apply b.equivFun.symm.injective
  rw [b.equivFun.symm_apply_apply, b.equivFun_symm_apply]
  calc
    ρ g v = ρ g (∑ i, b.equivFun v i • b i) := congrArg (ρ g) (b.sum_equivFun v).symm
    _ = ∑ i, diagonalRep χ g (b.equivFun v) i • b i := by
      simp only [map_sum, map_smul, hχ, smul_smul]
      apply Finset.sum_congr rfl
      intro i hi
      simp [diagonalRep, diagonalMap, mul_comm]

end BetaSep49.InvariantTheory
