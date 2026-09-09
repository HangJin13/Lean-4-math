import CharacterHelly
import OrbitSeparation

namespace BetaSep49.InvariantTheory
open scoped BigOperators
open MvPolynomial
variable {K : Type*} [Field K] {n : Nat}

def coordinateProjection (t : Fin 5 → Fin n) : Space K n →ₗ[K] Space K 5 :=
  LinearMap.pi (fun j => LinearMap.proj (t j))

 theorem projection_intertwines (χ : Fin n → Group21 →* Kˣ) (t : Fin 5 → Fin n)
    (g : Group21) (v : Space K n) :
    coordinateProjection t (diagonalRep χ g v) =
      diagonalRep (fun j => χ (t j)) g (coordinateProjection t v) := rfl

 theorem diagonal_orbit_five_helly (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ 21)
    (χ : Fin n → Group21 →* Kˣ) (v w : Space K n)
    (hl : ∀ t : Fin 5 → Fin n, SameOrbit (diagonalRep (fun j => χ (t j)))
      (coordinateProjection t v) (coordinateProjection t w)) :
    SameOrbit (diagonalRep χ) v w := by
  classical
  have hs (i : Fin n) : v i = 0 ↔ w i = 0 := by
    obtain ⟨g, hg⟩ := hl (fun _ => i)
    have hi := congrFun hg 0
    change (χ i g : K) * v i = w i at hi
    rw [← hi]
    simp
  by_cases hS : Nonempty {i : Fin n // v i ≠ 0}
  · letI := hS
    let u (i : {i : Fin n // v i ≠ 0}) : Kˣ :=
      Units.mk0 (w i / v i) (div_ne_zero (fun h => i.property ((hs i).mpr h)) i.property)
    have hc : ∀ t : Fin 5 → {i : Fin n // v i ≠ 0}, ∃ g : Group21,
        ∀ j, χ (t j) g = u (t j) := by
      intro t
      obtain ⟨g, hg⟩ := hl (fun j => (t j).val)
      refine ⟨g, fun j => Units.ext ?_⟩
      change (χ (t j) g : K) = w (t j) / v (t j)
      apply (eq_div_iff (t j).property).mpr
      exact congrFun hg j
    have hu (i : {i : Fin n // v i ≠ 0}) : u i ^ (21 : Nat) = 1 := by
      obtain ⟨g, hg⟩ := hc (fun _ => i)
      rw [← hg 0]
      exact character_pow21 _ _
    obtain ⟨g, hg⟩ := character_constraints_five_helly ζ hζ (fun i : {i : Fin n // v i ≠ 0} => χ i) u hu hc
    refine ⟨g, funext (fun i => ?_)⟩
    change (χ i g : K) * v i = w i
    by_cases hi : v i = 0
    · rw [hi, (hs i).mp hi, mul_zero]
    · have he := congrArg (fun z : Kˣ => (z : K)) (hg ⟨i, hi⟩)
      change (χ i g : K) = w i / v i at he
      exact (eq_div_iff hi).mp he
  · have hv (i : Fin n) : v i = 0 := by
      by_contra hi
      exact hS ⟨⟨i, hi⟩⟩
    refine ⟨1, funext (fun i => ?_)⟩
    change (χ i 1 : K) * v i = w i
    rw [hv i, (hs i).mp (hv i), mul_zero]

 theorem degreeBound_diagonal_all [IsAlgClosed K] [NeZero (21 : K)]
    (χ : Fin n → Group21 →* Kˣ) : DegreeBound (diagonalRep χ) 49 := by
  apply (degreeBound_iff_agreement _ _).mpr
  intro v w heq p hp
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_21 (K := K)
  let u : Kˣ := (hζ.isUnit (by decide)).unit
  have hu : IsPrimitiveRoot u 21 := IsPrimitiveRoot.coe_units_iff.mp (by simpa [u] using hζ)
  apply invariant_eq_of_sameOrbit (diagonal_orbit_five_helly u hu χ v w ?_) hp
  intro t
  apply sameOrbit_of_invariant_agreement
  apply (degreeBound_iff_agreement _ _).mp (degreeBound_diagonal_five (fun j => χ (t j)))
  intro q hq hqd
  have hh := heq (pullPolynomial (coordinateProjection t) q)
    (invariant_pullPolynomial _ (projection_intertwines χ t) hq)
    ((pullPolynomial_degree _ _).trans hqd)
  simpa only [eval_pullPolynomial] using hh

 theorem global_degree_bound_49 [IsAlgClosed K] [NeZero (21 : K)] : GlobalDegreeBound K 49 := by
  intro n ρ
  obtain ⟨e, χ, he⟩ := exists_diagonal_coordinates ρ
  exact degreeBound_of_linearEquiv e he (degreeBound_diagonal_all χ)

end BetaSep49.InvariantTheory
