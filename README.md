# lfunction-gaussian-lean

Lean 4 / Mathlib formalization of the explicit formula with Gaussian test functions for a primitive
Dirichlet L-function, and of four statements equivalent to the Riemann hypothesis for that
L-function. The same is done for the product ζ(s)·L(s, χ₅), χ₅ the quadratic character modulo 5.

The development is built on the folder `zeta23` of
[anthropics/formal-math](https://github.com/anthropics/formal-math), which supplies the explicit
formula for compactly supported test functions (`Zeta23.ThmE.EF_lit_chi_L`). It is the companion,
for Dirichlet L-functions, of [weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean),
which treats ζ.

## Paper

`paper/gaussian_dirichlet.pdf` — J. C. Kerr, *A Gaussian form of Weil's positivity criterion for
Dirichlet L-functions*, Zenodo, 2026, [doi:10.5281/zenodo.24875223](https://doi.org/10.5281/zenodo.24875223).

## What is proved

`χ` is a primitive Dirichlet character modulo `q > 1`, `κ = 0` if `χ` is even and `1` if it is odd.
The zeros `ρ` are those with `0 < Re ρ < 1`, `m_ρ` is the multiplicity and `γ_ρ = (ρ − 1/2)/i`.
For `b > 0` and real `α`:

```
gauss b α u    = exp (−b u² − i α u)
gaussHat b α z = ∫ gauss b α u · exp (i z u) du = √(π/b) · exp (−(z − α)² / (4b))

archTerm κ b α     = (1/2π) ∫ gaussHat b α r · Re ψ(1/4 + κ/2 + i r/2) dr
primePowerSum χ b α = ∑ₙ Λ(n)/√n · (χ(n) · gauss b α (log n) + conj χ(n) · gauss b α (−log n))
primeSum χ b α      = the same sum over primes only (Λ(n) replaced by log n for n prime, 0 otherwise)
arithSide χ b α     = archTerm κ b α + log (q/π) − primePowerSum χ b α
```

`GRH χ` is the statement that every zero `s` of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`.

| Statement | Lean theorem (namespace `LGauss`) | File |
|---|---|---|
| Gaussian explicit formula: `∑_ρ m_ρ · gaussHat b α (γ_ρ) = arithSide χ b α` for `b > 0` | `gaussian_explicit_formula` | `lg/LGauss/Dirichlet.lean` |
| The zero sum, the prime-power series and the archimedean integral converge absolutely | `summable_zero_sum`, `summable_primePowerSum`, `integrable_archTerm` | `lg/LGauss/Dirichlet.lean` |
| Sign criterion: `GRH χ` ⇔ `0 ≤ Re (arithSide χ b α)` for all `0 < b ≤ 1` and all `α` | `GRH_iff_arithSide_nonneg` | `lg/LGauss/Dirichlet.lean` |
| Two-point inequality under `GRH χ`, for all `b > 0`, `α`, `h`: `(Re A(α+h))² ≤ exp (h²/(2b)) · Re A(α) · Re A(α+2h)` with `A = arithSide χ b` | `twoPoint_of_GRH` | `lg/LGauss/Dirichlet.lean` |
| Two-point criterion. Hypothesis (seed): for every `0 < b ≤ 1` there is `α₀` with `0 < Re (arithSide χ b α₀)`. Under it, `GRH χ` ⇔ the two-point inequality for all `0 < b ≤ 1`, `α`, `h` | `GRH_iff_twoPoint`, `GRH_of_twoPoint` | `lg/LGauss/Dirichlet.lean` |
| `GRH χ` ⇔ for every `α` there is `C` with `‖arithSide χ b α‖ ≤ √(π/b) · C` for all `0 < b ≤ 1` | `GRH_iff_arithSide_bound` | `lg/LGauss/Dirichlet.lean` |
| The same with `primePowerSum χ b α` | `GRH_iff_primePowerSum_bound` | `lg/LGauss/Dirichlet.lean` |
| The same with `primeSum χ b α` | `GRH_iff_primeSum_bound` | `lg/LGauss/Dirichlet.lean` |
| `‖archTerm κ b α‖ ≤ √(π/b) · C · (9 + 2α²)` for `κ ≤ 1`, `0 < b ≤ 1` | `norm_archTerm_le` | `lg/LGauss/Dirichlet.lean` |
| Gaussian explicit formula for ζ | `zeta_gaussian_explicit_formula` | `lg/LGauss/Product.lean` |
| χ₅ is even and primitive | `χ₅_even`, `χ₅_isPrimitive` | `lg/LGauss/Sqrt5.lean` |
| Gaussian explicit formula for the zeros of ζ and of L(s, χ₅) together | `gaussian_explicit_formula_K`, `zerosK_stripFamily` | `lg/LGauss/Sqrt5.lean` |
| Sign criterion for ζ(s)·L(s, χ₅) | `RHzetaL5_iff_arithSideK_nonneg` | `lg/LGauss/Sqrt5.lean` |
| Two-point inequality and two-point criterion (with the seed hypothesis) for ζ(s)·L(s, χ₅) | `twoPoint_of_RHzetaL5`, `RHzetaL5_iff_twoPoint`, `RHzetaL5_of_twoPoint` | `lg/LGauss/Sqrt5.lean` |
| `O(b^(-1/2))` criterion for ζ(s)·L(s, χ₅): for the arithmetic side, and for the pole term minus the sum over primes | `RHzetaL5_iff_arithSideK_bound`, `RHzetaL5_iff_pole_primeSumK_bound` | `lg/LGauss/Sqrt5.lean` |

The main statements read, in Lean:

```lean
theorem gaussian_explicit_formula (hq : 1 < q) (hprim : χ.IsPrimitive) {b : ℝ} (hb : 0 < b)
    (α : ℝ) :
    ∑' ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ}, (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)
      = arithSide χ b α

theorem GRH_iff_arithSide_nonneg (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (arithSide χ b α).re

theorem GRH_iff_twoPoint (hq : 1 < q) (hprim : χ.IsPrimitive)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSide χ b α₀).re) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re

theorem GRH_iff_primeSum_bound (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primeSum χ b α‖ ≤ Real.sqrt (π / b) * C
```

`IsNontrivialZeroL`, `zeroMultL`, `gammaOf` are definitions of zeta23; `χ.LFunction` is Mathlib's
`DirichletCharacter.LFunction`.

## Files

All Lean sources are in `lg/` (16 files).

New in this repository:

- `lg/LGauss/Limit.lean`: passage from compactly supported test functions to Gaussians on the zero
  side, the prime side and the archimedean side.
- `lg/LGauss/Abstract.lean`: the Gaussian explicit formula and the three criteria for a zero
  configuration (`Zeta23.ZeroConfig`); the bound for the proper prime powers.
- `lg/LGauss/Dirichlet.lean`: primitive Dirichlet characters modulo `q > 1`.
- `lg/LGauss/Product.lean`: two zero configurations together; the ζ side.
- `lg/LGauss/Sqrt5.lean`: ζ(s)·L(s, χ₅).
- `lg/LGauss.lean`: imports the five files above.
- `lg/AxiomCheck.lean`: `#print axioms` for 25 theorems.

Taken from [weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean) at commit
`4c72ebdd5a530f2b1439dd09662f430ac305eac0` (same author, Apache-2.0):

- unchanged: `lg/Reduction.lean`, `lg/ExplicitFormula.lean`, `lg/HorizontalDecay.lean`,
  `lg/RealSideBound.lean`, `lg/ExpSumLowerBound.lean`;
- changed in four lemmas so that they compile with Lean v4.33.0-rc2: `lg/TestFunctions.lean`,
  `lg/GaussianTest.lean`. The diffs against that commit are `patches/TestFunctions.lean.patch` and
  `patches/GaussianTest.lean.patch`; they are already applied in `lg/` and are included as a record;
- `lg/PrimePowerBound.lean`: declarations copied from `GaussianTraceFormula.lean` and
  `FleetPrimeOnlyRH.lean` of that repository, as its header states.

By the same author, not part of weil-gaussian-lean:

- `lg/AbstractGaussianCriterion.lean`: the three criteria for an indexed family of complex numbers
  `t` with `|Im (t x)| < 1/2` and `∑ₓ 1 / (1 + (Re (t x))²) < ∞`.

Taken from upstream and not contained in this repository: everything in the namespace `Zeta23`,
in particular `Zeta23.ThmE.EF_lit_chi_L` and `Zeta23.WeilEF.EF_lit_zetaZeroConfig` (the explicit
formulas for compactly supported twice continuously differentiable test functions),
`localCountChi`, `zero_sum_inv_sq_gen`, `gammaFactsChi`, and the definitions of the zero sets.

## Build

The sources are compiled as an additional library inside a checkout of
[anthropics/formal-math](https://github.com/anthropics/formal-math), folder `zeta23`, at commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`. That folder pins Lean `v4.33.0-rc2`
(`zeta23/lean-toolchain`) and Mathlib revision `51e6992efd06126df61a496bebf8f49482a4e129`
(`zeta23/lakefile.toml`).

With this repository checked out as `lfunction-gaussian-lean` next to the clone:

```bash
git clone https://github.com/anthropics/formal-math
cd formal-math
git checkout 6bb031d7ecd6f25331359cd20e5d4333f389da9b
patch zeta23/lakefile.toml < ../lfunction-gaussian-lean/patches/zeta23-lakefile.toml.patch
cp -R ../lfunction-gaussian-lean/lg zeta23/lg
cd zeta23
lake exe cache get
lake build LGauss AxiomCheck
```

`patches/zeta23-lakefile.toml.patch` appends to `zeta23/lakefile.toml` the declaration of a library
`LGauss` with `srcDir = "lg"` and the eleven root modules. It is the only change to an upstream file.
`lake build LGauss AxiomCheck` compiles the sixteen files and the modules of zeta23 and Mathlib they
import, and prints the axioms of the 25 theorems of `lg/AxiomCheck.lean`.

## Build record

`verification/build.log` is the output of `lake build LGauss AxiomCheck` in that configuration
(Linux, aarch64); its last line is `Build completed successfully (8819 jobs).`
`verification/AxiomCheck.out` contains the 25 lines printed by `lg/AxiomCheck.lean`; each reads
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Not formalized

- The rewriting `primePowerSum χ b α = 2 Re ∑ₙ Λ(n) χ(n) n^(−1/2−iα) exp (−b log² n)`.
- The form of `archTerm` after the substitution `r = α + 2√b·u`.
- The rewriting of the sum over primes for ζ(s)·L(s, χ₅) as a sum over the prime ideals of
  `ℤ[(1+√5)/2]`.
- The identification of `LGauss.zetaArithSide` with `FleetFullLineArithmetic.rhs (gauss b α)` of
  weil-gaussian-lean, which is on Lean v4.35.0.

## Related formalizations

- [anthropics/formal-math](https://github.com/anthropics/formal-math), folder `zeta23`: the Lean
  development accompanying L. Alpöge and R. Furman, *More than two thirds of the zeta zeros are
  simple and on the critical line* ([arXiv:2608.13637](https://arxiv.org/abs/2608.13637)).
- Mathlib's Dirichlet L-functions: D. Loeffler and M. Stoll, *Formalizing zeta and L-functions in
  Lean* ([arXiv:2503.00959](https://arxiv.org/abs/2503.00959)).
- [ChironTheCentaur/rh-lab-littlewood-mod4](https://github.com/ChironTheCentaur/rh-lab-littlewood-mod4):
  applies `Zeta23.ThmE.EF_lit_chi_L` to the character modulo 4 with a test function of Ingham.
- [weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean): the same criteria for ζ.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/lfunction-gaussian-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## License

Lean sources: Apache-2.0. Credits and the description of changed files are in `NOTICE`.
Paper (`paper/`): CC BY 4.0.
