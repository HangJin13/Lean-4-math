import CRTFive

namespace BetaSep49.InvariantTheory
open scoped BigOperators
variable {K : Type*} [Field K] (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21)

def exp21 (a : ZMod 21) : Kˣ := rootChar ζ hζ (Multiplicative.ofAdd a)

 theorem exp21_injective : Function.Injective (exp21 ζ hζ) := by
  intro a b h
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h

 theorem exp21_add (a b : ZMod 21) : exp21 ζ hζ (a + b) = exp21 ζ hζ a * exp21 ζ hζ b :=
  (rootChar ζ hζ).map_mul _ _

noncomputable def log21 (u : Kˣ) (hu : u ^ (21 : Nat) = 1) : ZMod 21 :=
  (hζ.eq_pow_of_mem_rootsOfUnity hu).choose

 theorem exp21_log21 (u : Kˣ) (hu : u ^ (21 : Nat) = 1) :
    exp21 ζ hζ (log21 ζ hζ u hu) = u := by
  have hh := (hζ.eq_pow_of_mem_rootsOfUnity hu).choose_spec
  change ζ ^ (log21 ζ hζ u hu).val = u
  simp only [log21, ZMod.val_natCast, Nat.mod_eq_of_lt hh.1]
  exact hh.2

noncomputable def characterLog (χ : Group21 →* Kˣ) : (Fin 4 → ZMod 21) →+ ZMod 21 where
  toFun x := log21 ζ hζ (χ (Multiplicative.ofAdd x)) (character_pow21 χ _)
  map_zero' := by
    apply exp21_injective ζ hζ
    rw [exp21_log21]
    simp [exp21, rootChar]
  map_add' x y := by
    apply exp21_injective ζ hζ
    rw [exp21_add, exp21_log21, exp21_log21, exp21_log21]
    exact χ.map_mul _ _

 theorem exp21_characterLog (χ : Group21 →* Kˣ) (x : Fin 4 → ZMod 21) :
    exp21 ζ hζ (characterLog ζ hζ χ x) = χ (Multiplicative.ofAdd x) := exp21_log21 ζ hζ _ (character_pow21 χ _)

 theorem characterLog_coordinates (χ : Group21 →* Kˣ) (x : Fin 4 → ZMod 21) :
    characterLog ζ hζ χ x = ∑ j, characterLog ζ hζ χ (Pi.single j 1) * x j := by
  classical
  have hx : x = ∑ j, (x j).val • (Pi.single j (1 : ZMod 21) : Fin 4 → ZMod 21) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [Pi.single_apply, nsmul_eq_mul]
  conv_lhs => rw [hx]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact mul_comm _ _

/-- Simultaneous character-value constraints on C21^4 have Helly number at most five. -/
 theorem character_constraints_five_helly (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21) {ι : Type*} [Nonempty ι]
    (χ : ι → Group21 →* Kˣ) (u : ι → Kˣ) (hu : ∀ i, u i ^ (21 : Nat) = 1)
    (hlocal : ∀ t : Fin 5 → ι, ∃ g : Group21, ∀ j, χ (t j) g = u (t j)) :
    ∃ g : Group21, ∀ i, χ i g = u i := by
  let a (i : ι) (k : Fin 4) := characterLog ζ hζ (χ i) (Pi.single k 1)
  let b (i : ι) := log21 ζ hζ (u i) (hu i)
  have hl : ∀ t : Fin 5 → ι, ∃ x : Fin 4 → ZMod 21, ∀ j, ∑ k, a (t j) k * x k = b (t j) := by
    intro t
    obtain ⟨g, hg⟩ := hlocal t
    refine ⟨g.toAdd, fun j => ?_⟩
    change (∑ k, characterLog ζ hζ (χ (t j)) (Pi.single k 1) * g.toAdd k) = _
    rw [← characterLog_coordinates]
    apply exp21_injective ζ hζ
    rw [exp21_characterLog, exp21_log21]
    exact hg j
  obtain ⟨x, hx⟩ := linear_equations_mod21_five_helly a b hl
  refine ⟨Multiplicative.ofAdd x, fun i => ?_⟩
  rw [← exp21_characterLog ζ hζ, characterLog_coordinates]
  change exp21 ζ hζ (∑ k, a i k * x k) = u i
  rw [hx]
  exact exp21_log21 ζ hζ (u i) (hu i)

end BetaSep49.InvariantTheory


