import CoordinateTransport

namespace BetaSep49.InvariantTheory
open scoped BigOperators

 theorem exists_five_spanning {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]
    [Module.Finite F E] [Nonempty ι] (v : ι → E) (hd : Module.finrank F E ≤ 5) :
    ∃ t : Fin 5 → ι, Submodule.span F (Set.range (fun j => v (t j))) =
      Submodule.span F (Set.range v) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range v)
  choose a ha using hb
  let r := Module.finrank F (Submodule.span F (Set.range v))
  have hr : r ≤ 5 := (Submodule.finrank_le _).trans hd
  let t : Fin 5 → ι := fun j => if h : j.val < r then a ⟨j.val, h⟩ else Classical.choice inferInstance
  refine ⟨t, le_antisymm (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨t j, rfl⟩
  · rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hr⟩, ?_⟩
    change v (if h : i.val < r then a ⟨i.val, h⟩ else Classical.choice inferInstance) = b i
    rw [dif_pos i.isLt]
    exact ha i

noncomputable def affineRow {F : Type*} [Field F] (a : Fin 4 → F) (b : F) : Fin 5 → F :=
  Fin.lastCases (-b) a

noncomputable def affineEvaluation {F : Type*} [Field F] (x : Fin 4 → F) :
    (Fin 5 → F) →ₗ[F] F where
  toFun r := ∑ j, r j * Fin.lastCases 1 x j
  map_add' r s := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c r := by simp [mul_assoc, Finset.mul_sum]

 theorem affineEvaluation_row {F : Type*} [Field F] (a x : Fin 4 → F) (b : F) :
    affineEvaluation x (affineRow a b) = (∑ j, a j * x j) - b := by
  dsimp only [affineEvaluation, affineRow, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one, sub_eq_add_neg]

/-- Every locally consistent five-equation subsystem over a field gives a global solution. -/
 theorem linear_equations_five_helly {F ι : Type*} [Field F] [Nonempty ι]
    (a : ι → Fin 4 → F) (b : ι → F)
    (hlocal : ∀ t : Fin 5 → ι, ∃ x : Fin 4 → F, ∀ j, ∑ k, a (t j) k * x k = b (t j)) :
    ∃ x : Fin 4 → F, ∀ i, ∑ k, a i k * x k = b i := by
  obtain ⟨t, ht⟩ := exists_five_spanning (F := F) (fun i => affineRow (a i) (b i)) (by simp)
  obtain ⟨x, hx⟩ := hlocal t
  refine ⟨x, fun i => ?_⟩
  have hker : Submodule.span F (Set.range (fun j => affineRow (a (t j)) (b (t j)))) ≤
      LinearMap.ker (affineEvaluation x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change affineEvaluation x (affineRow _ _) = 0
    rw [affineEvaluation_row, hx, sub_self]
  rw [ht] at hker
  have hh := hker (Submodule.subset_span (Set.mem_range_self i))
  change affineEvaluation x (affineRow (a i) (b i)) = 0 at hh
  rw [affineEvaluation_row, sub_eq_zero] at hh
  exact hh

end BetaSep49.InvariantTheory



