import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.ENat.Lattice

/-!
The representation-theoretic definitions in the original prompt.
All finite-dimensional representations are expressed in coordinates K^n.
There is no assumed equality with a zero-sum invariant in these definitions.
-/
namespace BetaSep49.InvariantTheory

abbrev Group21 := Multiplicative (Fin 4 → ZMod 21)
abbrev Space (K : Type*) (n : Nat) := Fin n → K
abbrev Polynomial (K : Type*) [Field K] (n : Nat) := MvPolynomial (Fin n) K
abbrev Rep (K : Type*) [Field K] (n : Nat) := Representation K Group21 (Space K n)

variable {K : Type*} [Field K] {n : Nat}

def SameOrbit (ρ : Rep K n) (v w : Space K n) : Prop := ∃ g, ρ g v = w

def IsInvariant (ρ : Rep K n) (p : Polynomial K n) : Prop :=
  ∀ (g : Group21) (v : Space K n), MvPolynomial.eval (ρ g v) p = MvPolynomial.eval v p

def Distinguishable (ρ : Rep K n) (v w : Space K n) : Prop :=
  ∃ p : Polynomial K n, IsInvariant ρ p ∧ MvPolynomial.eval v p ≠ MvPolynomial.eval w p

def DegreeBound (ρ : Rep K n) (d : Nat) : Prop :=
  ∀ v w : Space K n, Distinguishable ρ v w →
    ∃ p : Polynomial K n, IsInvariant ρ p ∧ p.totalDegree ≤ d ∧
      MvPolynomial.eval v p ≠ MvPolynomial.eval w p

def GlobalDegreeBound (K : Type*) [Field K] (d : Nat) : Prop :=
  ∀ (n : Nat) (ρ : Rep K n), DegreeBound ρ d

/-- Infimum of genuine universal polynomial degree bounds; infinity if none exists. -/
noncomputable def betaSep (K : Type*) [Field K] : ℕ∞ :=
  sInf ((fun d : Nat => (d : ℕ∞)) '' {d | GlobalDegreeBound K d})

def IsSeparatingNoetherNumber (K : Type*) [Field K] (d : Nat) : Prop :=
  GlobalDegreeBound K d ∧ ∀ e : Nat, GlobalDegreeBound K e → d ≤ e

theorem invariant_eq_of_sameOrbit {ρ : Rep K n} {v w : Space K n}
    (h : SameOrbit ρ v w) {p : Polynomial K n} (hp : IsInvariant ρ p) :
    MvPolynomial.eval v p = MvPolynomial.eval w p := by
  obtain ⟨g, rfl⟩ := h
  exact (hp g v).symm

theorem distinguishable_not_sameOrbit {ρ : Rep K n} {v w : Space K n}
    (h : Distinguishable ρ v w) : ¬ SameOrbit ρ v w := by
  obtain ⟨p, hp, hneq⟩ := h
  exact fun horbit => hneq (invariant_eq_of_sameOrbit horbit hp)

theorem degreeBound_mono {ρ : Rep K n} {d e : Nat}
    (h : DegreeBound ρ d) (hde : d ≤ e) : DegreeBound ρ e := by
  intro v w hvw
  obtain ⟨p, hp, hd, hneq⟩ := h v w hvw
  exact ⟨p, hp, hd.trans hde, hneq⟩

theorem globalDegreeBound_mono {d e : Nat}
    (h : GlobalDegreeBound K d) (hde : d ≤ e) : GlobalDegreeBound K e := by
  intro n ρ
  exact degreeBound_mono (h n ρ) hde

theorem degreeBound_iff_agreement (ρ : Rep K n) (d : Nat) :
    DegreeBound ρ d ↔
    ∀ v w : Space K n,
      (∀ p : Polynomial K n, IsInvariant ρ p → p.totalDegree ≤ d →
        MvPolynomial.eval v p = MvPolynomial.eval w p) →
      ∀ p : Polynomial K n, IsInvariant ρ p →
        MvPolynomial.eval v p = MvPolynomial.eval w p := by
  constructor
  · intro h v w heq p hp
    by_contra hneq
    obtain ⟨q, hq, hd, hqneq⟩ := h v w ⟨p, hp, hneq⟩
    exact hqneq (heq q hq hd)
  · intro h v w hvw
    by_contra hnone
    push_neg at hnone
    obtain ⟨p, hp, hneq⟩ := hvw
    exact hneq (h v w hnone p hp)

theorem betaSep_eq_of_least {d : Nat} (h : IsSeparatingNoetherNumber K d) :
    betaSep K = (d : ℕ∞) := by
  apply le_antisymm
  · exact sInf_le ⟨d, h.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨e, he, rfl⟩
    exact WithTop.coe_le_coe.mpr (h.2 e he)

/-- The field assumptions really provide the required roots of unity. -/
theorem exists_primitive_root_21 [IsAlgClosed K] [NeZero (21 : K)] :
    ∃ ζ : K, IsPrimitiveRoot ζ 21 := HasEnoughRootsOfUnity.exists_primitiveRoot K 21

end BetaSep49.InvariantTheory
