import Generation
import Diagonal

namespace BetaSep49
variable {A : Type*} [CommGroup A]

def laurent (v : Fin 5 → A) (a : Vec) : A :=
  v 0 ^ a.x₁ * v 1 ^ a.x₂ * v 2 ^ a.x₃ * v 3 ^ a.x₄ * v 4 ^ a.x₅

theorem laurent_zero (v : Fin 5 → A) : laurent v zero = 1 := by simp [laurent, zero]
theorem laurent_add (v : Fin 5 → A) (a b : Vec) :
    laurent v (plus a b) = laurent v a * laurent v b := by
  simp only [laurent, plus, zpow_add]
  ac_rfl
theorem laurent_scale (v : Fin 5 → A) (k : Int) (a : Vec) :
    laurent v (scale k a) = laurent v a ^ k := by
  simp only [laurent, scale, mul_zpow, ← zpow_mul]
  simp only [Int.mul_comm]

theorem zpow_mod21 (u : A) (hu : u ^ (21 : Nat) = 1) (z : Int) :
    u ^ (z % 21) = u ^ z := by
  have hz : u ^ (21 : Int) = 1 := by
    change u ^ ((21 : Nat) : Int) = 1
    rw [zpow_natCast]
    exact hu
  calc
    u ^ (z % 21) = u ^ (z % 21 + 21 * (z / 21)) := by
      rw [zpow_add, zpow_mul, hz, one_zpow, mul_one]
    _ = u ^ z := by rw [Int.emod_add_ediv]

theorem laurent_congr (v : Fin 5 → A) (hv : ∀ i, v i ^ (21 : Nat) = 1)
    {a b : Vec} (hab : SameResidues a b) : laurent v a = laurent v b := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hab
  have aux (i : Fin 5) (x y : Int) (h : x % 21 = y % 21) : v i ^ x = v i ^ y := by
    rw [← zpow_mod21 (v i) (hv i) x, ← zpow_mod21 (v i) (hv i) y, h]
  simp only [laurent, aux 0 _ _ h₁, aux 1 _ _ h₂, aux 2 _ _ h₃,
    aux 3 _ _ h₄, aux 4 _ _ h₅]

def characterLattice {I : Type*} (χ : I → Fin 5 → A)
    (hχ : ∀ g i, χ g i ^ (21 : Nat) = 1) : RelationLattice where
  holds a := ∀ g, laurent (χ g) a = 1
  zero_mem := fun _ => laurent_zero _
  add_mem := by
    intro a b ha hb g
    rw [laurent_add, ha g, hb g, one_mul]
  scale_mem := by
    intro k a ha g
    rw [laurent_scale, ha g, one_zpow]
  congr_mem := by
    intro a b hab ha g
    rw [← laurent_congr (χ g) (hχ g) hab]
    exact ha g

theorem laurent_eq_of_shortSpan (R : RelationLattice) {d : Int}
    (v w : Fin 5 → A)
    (h : ∀ b, Block R b → length b < d → laurent v b = laurent w b)
    {a : Vec} (ha : ShortSpan R d a) : laurent v a = laurent w a := by
  induction ha with
  | zero => rw [laurent_zero, laurent_zero]
  | generator hb hl => exact h _ hb hl
  | add _ _ ih₁ ih₂ => rw [laurent_add, laurent_add, ih₁, ih₂]
  | scale k _ ih => rw [laurent_scale, laurent_scale, ih]

/-- Integer relation generation transfers equality of short monomials to all relations. -/
theorem laurent_eq_of_degree49 (R : RelationLattice) (v w : Fin 5 → A)
    (h : ∀ b, Block R b → length b ≤ 49 → laurent v b = laurent w b)
    {a : Vec} (ha : R.holds a) : laurent v a = laurent w a := by
  exact laurent_eq_of_shortSpan R v w (fun b hb hl => h b hb (by omega))
    (relation_generated_le_49 R ha)

abbrev Mask := Fin 5 → Bool
def project (s : Mask) (a : Vec) : Vec :=
  ⟨if s 0 then a.x₁ else 0, if s 1 then a.x₂ else 0, if s 2 then a.x₃ else 0,
   if s 3 then a.x₄ else 0, if s 4 then a.x₅ else 0⟩

theorem project_zero (s : Mask) : project s zero = zero := by
  apply vec_ext <;> simp [project, zero]
theorem project_add (s : Mask) (a b : Vec) : project s (plus a b) = plus (project s a) (project s b) := by
  apply vec_ext <;> simp only [project, plus] <;> split <;> simp_all
theorem project_scale (s : Mask) (k : Int) (a : Vec) : project s (scale k a) = scale k (project s a) := by
  apply vec_ext <;> simp only [project, scale] <;> split <;> simp_all
theorem project_idem (s : Mask) (a : Vec) : project s (project s a) = project s a := by
  apply vec_ext <;> simp only [project] <;> split <;> simp_all
theorem project_nonneg (s : Mask) {a : Vec} (ha : Nonneg a) : Nonneg (project s a) := by
  dsimp [Nonneg] at *
  dsimp [project]
  constructor
  · split <;> omega
  constructor
  · split <;> omega
  constructor
  · split <;> omega
  constructor <;> split <;> omega
theorem project_length_le (s : Mask) {a : Vec} (ha : Nonneg a) : length (project s a) ≤ length a := by
  dsimp [Nonneg] at ha
  dsimp [length, project]
  split_ifs <;> omega
theorem project_congr (s : Mask) {a b : Vec} (hab : SameResidues a b) :
    SameResidues (project s a) (project s b) := by
  dsimp [SameResidues] at *
  dsimp [project]
  constructor
  · split <;> simp_all
  constructor
  · split <;> simp_all
  constructor
  · split <;> simp_all
  constructor <;> split <;> simp_all

def projectedLattice (R : RelationLattice) (s : Mask) : RelationLattice where
  holds a := R.holds (project s a)
  zero_mem := by rw [project_zero]; exact R.zero_mem
  add_mem := by intro a b ha hb; rw [project_add]; exact R.add_mem ha hb
  scale_mem := by intro k a ha; rw [project_scale]; exact R.scale_mem k ha
  congr_mem := fun hab ha => R.congr_mem (project_congr s hab) ha

/-- Every subset of the five coordinates is handled with its own support condition. -/
theorem laurent_eq_of_supported_degree49 (R : RelationLattice) (s : Mask) (v w : Fin 5 → A)
    (h : ∀ b, Block R b → project s b = b → length b ≤ 49 → laurent v b = laurent w b)
    {a : Vec} (ha : R.holds a) (hsa : project s a = a) : laurent v a = laurent w a := by
  have hs : (projectedLattice R s).holds a := by change R.holds (project s a); rwa [hsa]
  have hspan := relation_generated_le_49 (projectedLattice R s) hs
  have hh : laurent v (project s a) = laurent w (project s a) := by
    clear ha hsa hs
    induction hspan with
    | zero => rw [project_zero, laurent_zero, laurent_zero]
    | generator hb hl =>
      exact h _ ⟨hb.1, project_nonneg s hb.2⟩ (project_idem s _)
        (by have := project_length_le s hb.2; omega)
    | add _ _ ih₁ ih₂ => rw [project_add, laurent_add, laurent_add, ih₁, ih₂]
    | scale k _ ih => rw [project_scale, laurent_scale, laurent_scale, ih]
  rwa [hsa] at hh

end BetaSep49
