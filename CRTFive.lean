import FiveHelly

namespace BetaSep49.InvariantTheory
open scoped BigOperators
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def crt21 : ZMod 21 ≃+* ZMod 3 × ZMod 7 := ZMod.chineseRemainder (m := 3) (n := 7) (by decide)
def mod3 : ZMod 21 →+* ZMod 3 := (RingHom.fst _ _).comp crt21.toRingHom
def mod7 : ZMod 21 →+* ZMod 7 := (RingHom.snd _ _).comp crt21.toRingHom

 theorem projected_equations_solvable {F ι : Type*} [Field F] [Nonempty ι]
    (π : ZMod 21 →+* F) (a : ι → Fin 4 → ZMod 21) (b : ι → ZMod 21)
    (hlocal : ∀ t : Fin 5 → ι, ∃ x : Fin 4 → ZMod 21,
      ∀ j, ∑ k, a (t j) k * x k = b (t j)) :
    ∃ x : Fin 4 → F, ∀ i, ∑ k, π (a i k) * x k = π (b i) := by
  apply linear_equations_five_helly
  intro t
  obtain ⟨x, hx⟩ := hlocal t
  refine ⟨fun k => π (x k), fun j => ?_⟩
  simpa only [map_sum, map_mul] using congrArg π (hx j)

 theorem linear_equations_mod21_five_helly {ι : Type*} [Nonempty ι]
    (a : ι → Fin 4 → ZMod 21) (b : ι → ZMod 21)
    (hlocal : ∀ t : Fin 5 → ι, ∃ x : Fin 4 → ZMod 21,
      ∀ j, ∑ k, a (t j) k * x k = b (t j)) :
    ∃ x : Fin 4 → ZMod 21, ∀ i, ∑ k, a i k * x k = b i := by
  obtain ⟨x3, hx3⟩ := projected_equations_solvable (F := ZMod 3) mod3 a b hlocal
  obtain ⟨x7, hx7⟩ := projected_equations_solvable (F := ZMod 7) mod7 a b hlocal
  refine ⟨fun k => crt21.symm (x3 k, x7 k), fun i => crt21.injective ?_⟩
  apply Prod.ext
  · change mod3 _ = mod3 _
    simp only [map_sum, map_mul]
    have he k : mod3 (crt21.symm (x3 k, x7 k)) = x3 k := by
      simp [mod3]
    simp only [he]
    exact hx3 i
  · change mod7 _ = mod7 _
    simp only [map_sum, map_mul]
    have he k : mod7 (crt21.symm (x3 k, x7 k)) = x7 k := by
      simp [mod7]
    simp only [he]
    exact hx7 i

end BetaSep49.InvariantTheory


