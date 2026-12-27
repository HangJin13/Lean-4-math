# The separating Noether number of C₂₁⁴ in Lean 4

[![Lean proof verification](https://github.com/HangJin13/Lean-4-math/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HangJin13/Lean-4-math/actions/workflows/lean.yml)

**Degree 49 always suffices, and degree 48 can fail.** This project uses Lean 4 and Mathlib to prove the following result for the direct product of four cyclic groups of order 21.

$$
\beta_{\mathrm{sep}}(C_{21}^{4}) = 49.
$$

Let $K$ be an algebraically closed field whose characteristic does not divide 21. For any finite-dimensional representation of $C_{21}^{4}$ over $K$, suppose an invariant polynomial takes different values at two points. The theorem guarantees that an invariant polynomial of total degree at most 49 also distinguishes them. A five-dimensional example shows that no smaller bound works in general.

[Final theorem](Results.lean) · [Definitions](InvariantDefinitions.lean) · [Axiom audit](Audit.lean) · [Original problem](source/prompt.txt)

## What Lean proves

[InvariantDefinitions.lean](InvariantDefinitions.lean) represents each finite-dimensional space in coordinates as `Fin n → K`. The dimension `n` ranges over all natural numbers, and the representation need not be faithful.

In [Results.lean](Results.lean), `separatingNoetherNumber_49` proves that 49 is the least universal degree bound. The theorem `betaSep_eq_49` gives the corresponding equality in `ℕ∞`, the natural numbers extended by infinity.

This example checks the theorem using only the stated field assumptions.

```lean
import Results

example (K : Type*) [Field K] [IsAlgClosed K] [NeZero (21 : K)] :
    BetaSep49.InvariantTheory.betaSep K = (49 : ℕ∞) :=
  BetaSep49.InvariantTheory.betaSep_eq_49

#print axioms BetaSep49.InvariantTheory.betaSep_eq_49
```

## Why 48 fails

Fix a primitive 21st root of unity $\zeta$ in $K$. The [lower-bound construction](InvariantLowerBound.lean) gives a diagonal representation on $K^5$ and two points

$$
v=(1,1,1,1,1), \qquad w=(1,\zeta^7,1,1,1).
$$

The invariant monomial

$$
x_1^{20}x_2x_3^{20}x_4x_5^7
$$

has total degree 49. Its values at $v$ and $w$ are $1$ and $\zeta^7$, respectively. In every invariant monomial of degree below 49, the exponent of $x_2$ is divisible by 3. Since $(\zeta^7)^3=1$, all such monomials agree at the two points. The same holds for every invariant polynomial of degree below 49.

The exponent vector `(20, 1, 20, 1, 7)` gives a zero-sum relation among the five character weights `(1, 0, 14, 0)`, `(1, 0, 0, 1)`, `(0, 1, 0, 1)`, `(0, 1, 0, 0)`, and `(0, 0, 20, 0)` modulo 21.

## Why 49 suffices in every dimension

1. **Diagonalize the representation.** The group acts by commuting semisimple operators. A common eigenbasis gives diagonal coordinates. Pulling back a polynomial along a linear change of coordinates preserves invariance for the corresponding action and cannot increase total degree.
2. **Prove the bound in five coordinates.** The invariants $x_i^{21}$ detect which coordinates vanish. On the common support of the two points, every integer relation among the character weights is an integer combination of nonnegative relations of length at most 49 supported there. Thus, if two points agree on invariants of degree at most 49, they agree on every invariant monomial.
3. **Pass from five coordinates to all coordinates.** For a diagonal action, checking whether two points lie in the same orbit leads to linear congruences in four unknowns modulo 21. Over each of the fields of orders 3 and 7, the augmented rows lie in a five-dimensional space. In each field, at most five rows span all the rows, so solving those equations suffices. The Chinese remainder theorem combines the two solutions into one modulo 21.
4. **Conclude the global bound.** Pulling back along each five-coordinate projection preserves the degree bound. Since invariant polynomials separate distinct orbits, agreement through degree 49 puts the two projected points in the same orbit for every such projection. Step 3 then gives a single group element carrying one point to the other in all coordinates.

### Guide to the proof

| Part of the proof | Lean modules |
| --- | --- |
| Representations, invariant polynomials, and separating degree | [InvariantDefinitions](InvariantDefinitions.lean), [Diagonal](Diagonal.lean) |
| The five-dimensional example | [InvariantLowerBound](InvariantLowerBound.lean) |
| Zero-sum relations and generation with restricted support | [BetaSep49](BetaSep49.lean), [Generation](Generation.lean), [Laurent](Laurent.lean) |
| The upper bound in five coordinates | [UpperFive](UpperFive.lean) |
| Simultaneous diagonalization and linear changes of coordinates | [RepresentationDecomposition](RepresentationDecomposition.lean), [CoordinateTransport](CoordinateTransport.lean) |
| Local solvability and character constraints | [FiveHelly](FiveHelly.lean), [CRTFive](CRTFive.lean), [CharacterHelly](CharacterHelly.lean) |
| Separation of distinct orbits and the upper bound in every dimension | [OrbitSeparation](OrbitSeparation.lean), [GlobalUpper](GlobalUpper.lean) |
| The exact value and its axiom dependencies | [Results](Results.lean), [Audit](Audit.lean) |

## Reproduce the verification

The project uses Lean 4.19.0 and Mathlib v4.19.0. The [toolchain file](lean-toolchain) and [Lake manifest](lake-manifest.json) pin the versions. With Lean and Lake installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the full types of the main theorems and checks their axiom dependencies. The final theorem depends only on the following standard axioms.

```text
[propext, Classical.choice, Quot.sound]
```

The proof uses no `sorry`, `admit`, custom axioms, or `native_decide`. [GitHub Actions](.github/workflows/lean.yml) builds the project and runs the audit on pushes and pull requests. [verification.txt](verification.txt) records the original local build and audit.

## Relation to the informal proof

The [original solution](source/answer.txt) cites M. Domokos, “Degree bound for separating invariants of abelian groups,” Corollary 2.6, for a characterization in terms of group atoms. Here a `GroupAtom` is a nonzero nonnegative relation that cannot be expressed as an integer linear combination of strictly shorter nonnegative relations.

[BetaSep49.lean](BetaSep49.lean) uses only Lean's standard library. Its conditional lemma `beta_sep_eq_49_of_characterization` records how the zero-sum calculation implies the result given that characterization. The separate lemma `betaSep_eq_49_of_global_upper` takes the upper bound as a hypothesis. The final theorem `betaSep_eq_49` proves the result directly from the definitions, using the formalized lower and upper bounds. It requires neither hypothesis.
