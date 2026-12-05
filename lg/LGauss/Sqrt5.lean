import LGauss.Product
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Gaussian criteria for `ζ(s) · L(s, χ₅)`

`χ₅` is the quadratic character modulo 5 (even, primitive). The zero family is the union, with
multiplicity, of the nontrivial zeros of `ζ` and of `L(s, χ₅)`; the arithmetic side is the sum
`arithSideK b α = zetaArithSide b α + arithSide χ₅ b α`.

* `χ₅_isPrimitive`, `χ₅_even`, `parity_χ₅`.
* `RHzetaL5` : every zero of `ζ(s) · L(s, χ₅)` with `0 < Re s < 1` has `Re s = 1/2`.
* `gaussian_explicit_formula_K` : the trace over the union equals `arithSideK b α`.
* `RHzetaL5_iff_arithSideK_nonneg` : sign criterion.
* `twoPoint_of_RHzetaL5`, `RHzetaL5_of_twoPoint`, `RHzetaL5_iff_twoPoint` : two-point criterion.
* `RHzetaL5_iff_arithSideK_bound`, `RHzetaL5_iff_pole_primeSumK_bound` : `O(b^{-1/2})` criterion
  for the arithmetic side, and for the pole term minus the sum over primes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace LGauss

open GaussianTest Zeta23 Zeta23.ThmE

local notation "Λ" => ArithmeticFunction.vonMangoldt

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## The character -/

/-- The quadratic character modulo 5 (the Legendre symbol `(·/5)`), with values in `ℂ`. -/
def χ₅ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

lemma χ₅_apply (a : ZMod 5) : χ₅ a = ((quadraticChar (ZMod 5) a : ℤ) : ℂ) := rfl

lemma χ₅_two : χ₅ 2 = -1 := by
  have h : ¬ IsSquare (2 : ZMod 5) := by
    rintro ⟨r, hr⟩
    revert r
    decide
  rw [χ₅_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  norm_num

lemma χ₅_neg_one : χ₅ (-1) = 1 := by
  have h0 : (-1 : ZMod 5) ≠ 0 := by decide
  have h : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  rw [χ₅_apply, (quadraticChar_one_iff_isSquare h0).mpr h]
  norm_num

/-- `χ₅` is even. -/
theorem χ₅_even : χ₅.Even := χ₅_neg_one

theorem parity_χ₅ : parity χ₅ = 0 := by
  unfold parity
  exact if_pos χ₅_even

/-- `χ₅` is primitive. -/
theorem χ₅_isPrimitive : χ₅.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp
    (DirichletCharacter.conductor_dvd_level χ₅) with h | h
  · exfalso
    have h1 : χ₅ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h
    have h2 := χ₅_two
    have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
    rw [h1, MulChar.one_apply hu] at h2
    norm_num at h2
  · exact h

lemma one_lt_five : 1 < 5 := by norm_num

/-! ## The zero family and the arithmetic side -/

/-- The zero configuration of `L(s, χ₅)`. -/
abbrev Z5 : ZeroConfig := LZeros (LSeam_of one_lt_five χ₅_isPrimitive)

/-- **RH for `ζ(s) · L(s, χ₅)`**: every zero of the product with `0 < Re s < 1` has
`Re s = 1/2`. -/
def RHzetaL5 : Prop :=
  ∀ s : ℂ, riemannZeta s * χ₅.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- The arithmetic side for `ζ(s) · L(s, χ₅)`: the sum of the two arithmetic sides. -/
def arithSideK (b α : ℝ) : ℂ := zetaArithSide b α + arithSide χ₅ b α

/-- The sum over primes for `ζ(s) · L(s, χ₅)`:
`∑_p log p · p^{-1/2} (1 + χ₅(p)) (g(log p) + g(−log p))` written as the sum of the two sums. -/
def primeSumK (b α : ℝ) : ℂ := zetaPrimeSum b α + primeSum χ₅ b α

lemma RHzetaL5_iff_onLine :
    RHzetaL5 ↔ ((∀ ρ ∈ zetaZeroConfig.carrier, ρ.re = 1 / 2) ∧
      (∀ ρ ∈ Z5.carrier, ρ.re = 1 / 2)) := by
  constructor
  · intro h
    exact ⟨fun ρ hρ => h ρ (by rw [hρ.1, zero_mul]) hρ.2.1 hρ.2.2,
      fun ρ hρ => h ρ (by rw [hρ.1, mul_zero]) hρ.2.1 hρ.2.2⟩
  · rintro ⟨h1, h2⟩ s hs h0 h1'
    rcases mul_eq_zero.mp hs with h | h
    · exact h1 s ⟨h, h0, h1'⟩
    · exact h2 s ⟨h, h0, h1'⟩

/-- **The ordinates of the zeros of `ζ` and of `L(s, χ₅)`, together with multiplicity, form a
`StripFamily`.** -/
theorem zerosK_stripFamily :
    AbstractGaussianCriterion.StripFamily (ordPair zetaZeroConfig Z5) :=
  stripFamily_pair zetaZeroConfig Z5 zetaZeros_open summable_zetaZeros
    (zeros_open one_lt_five χ₅_isPrimitive) (summable_zeros one_lt_five χ₅_isPrimitive)

/-- **Gaussian explicit formula for `ζ(s) · L(s, χ₅)`**: the trace over the union of the two zero
families equals the sum of the two arithmetic sides. -/
theorem gaussian_explicit_formula_K {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' x : Idx zetaZeroConfig ⊕ Idx Z5, gaussHat b α (ordPair zetaZeroConfig Z5 x)
      = arithSideK b α :=
  tsum_pair zetaZeroConfig Z5 zetaZeros_open summable_zetaZeros
    (zeros_open one_lt_five χ₅_isPrimitive) (summable_zeros one_lt_five χ₅_isPrimitive)
    (A₁ := zetaArithSide) (A₂ := arithSide χ₅)
    (fun _ hb α => zeta_gaussian_explicit_formula hb α)
    (fun _ hb α => gaussian_explicit_formula one_lt_five χ₅_isPrimitive hb α) hb α

lemma RHzetaL5_iff_im_eq_zero :
    RHzetaL5 ↔ ∀ x : Idx zetaZeroConfig ⊕ Idx Z5, (ordPair zetaZeroConfig Z5 x).im = 0 :=
  RHzetaL5_iff_onLine.trans (onLine_pair_iff zetaZeroConfig Z5)

/-! ## The criteria -/

/-- **Gaussian sign criterion for `ζ(s) · L(s, χ₅)`.** -/
theorem RHzetaL5_iff_arithSideK_nonneg :
    RHzetaL5 ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (arithSideK b α).re :=
  RHzetaL5_iff_im_eq_zero.trans
    (family_iff_nonneg zerosK_stripFamily (fun _ hb α => gaussian_explicit_formula_K hb α))

/-- Under `RHzetaL5` the two-point inequality holds for every `b > 0`, `α`, `h`. -/
theorem twoPoint_of_RHzetaL5 (hR : RHzetaL5) {b : ℝ} (hb : 0 < b) (α h : ℝ) :
    (arithSideK b (α + h)).re ^ 2
      ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSideK b α).re * (arithSideK b (α + 2 * h)).re :=
  family_twoPoint zerosK_stripFamily (fun _ hb α => gaussian_explicit_formula_K hb α)
    (RHzetaL5_iff_im_eq_zero.mp hR) hb α h

/-- The two-point inequality for all `0 < b ≤ 1`, `α`, `h`, with one positive value of the
arithmetic side at each width, implies `RHzetaL5`. -/
theorem RHzetaL5_of_twoPoint
    (hlc : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSideK b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSideK b α).re * (arithSideK b (α + 2 * h)).re)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSideK b α₀).re) :
    RHzetaL5 :=
  RHzetaL5_iff_im_eq_zero.mpr
    (family_of_twoPoint zerosK_stripFamily (fun _ hb α => gaussian_explicit_formula_K hb α)
      hlc hseed)

/-- **Two-point criterion for `ζ(s) · L(s, χ₅)`**, given one positive value of the arithmetic
side at each width `0 < b ≤ 1`. -/
theorem RHzetaL5_iff_twoPoint
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSideK b α₀).re) :
    RHzetaL5 ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSideK b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSideK b α).re * (arithSideK b (α + 2 * h)).re :=
  ⟨fun hR _ hb _ α h => twoPoint_of_RHzetaL5 hR hb α h,
    fun hlc => RHzetaL5_of_twoPoint hlc hseed⟩

/-- **`O(b^{-1/2})` criterion for the arithmetic side of `ζ(s) · L(s, χ₅)`.** -/
theorem RHzetaL5_iff_arithSideK_bound :
    RHzetaL5 ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖arithSideK b α‖ ≤ Real.sqrt (π / b) * C :=
  RHzetaL5_iff_im_eq_zero.trans
    (family_iff_norm_le zerosK_stripFamily (fun _ hb α => gaussian_explicit_formula_K hb α))

lemma norm_real_le_sqrt_mul (x : ℝ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ‖((x : ℝ) : ℂ)‖ ≤ Real.sqrt (π / b) * |x| := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_sqrt_pi_div hb hb1)

/-- **`O(b^{-1/2})` criterion over primes for `ζ(s) · L(s, χ₅)`**: `RHzetaL5` iff for every `α`
the pole term minus the sum over primes is bounded by `√(π/b) · C` on `0 < b ≤ 1`. -/
theorem RHzetaL5_iff_pole_primeSumK_bound :
    RHzetaL5 ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖poleTerm b α - primeSumK b α‖ ≤ Real.sqrt (π / b) * C := by
  obtain ⟨C₀, hC₀, hA₀⟩ := norm_archTerm_le (κ := 0) zero_le_one
  obtain ⟨C₁, hC₁, hA₁⟩ := norm_archTerm_le (parity_le_one χ₅)
  obtain ⟨K, hK, hD⟩ := norm_twSum_sub_le
  rw [RHzetaL5_iff_arithSideK_bound]
  refine forall_congr' (fun α => ?_)
  refine bound_iff_of_sub_le (F := fun b => arithSideK b α)
    (G := fun b => poleTerm b α - primeSumK b α)
    (D := C₀ * (9 + 2 * α ^ 2) + C₁ * (9 + 2 * α ^ 2) + |Real.log π|
      + |Real.log (((5 : ℕ) : ℝ) / π)| + K + K) (fun b hb hb1 => ?_)
  have e : arithSideK b α - (poleTerm b α - primeSumK b α)
      = (archTerm 0 b α + archTerm (parity χ₅) b α)
        + (-((Real.log π : ℝ) : ℂ) + ((Real.log (((5 : ℕ) : ℝ) / π) : ℝ) : ℂ))
        - ((zetaPrimePowerSum b α - zetaPrimeSum b α)
          + (primePowerSum χ₅ b α - primeSum χ₅ b α)) := by
    unfold arithSideK zetaArithSide arithSide primeSumK
    ring
  have h1 := hA₀ α b hb hb1
  have h2 := hA₁ α b hb hb1
  have h3 : ‖-((Real.log π : ℝ) : ℂ)‖ ≤ Real.sqrt (π / b) * |Real.log π| := by
    rw [norm_neg]; exact norm_real_le_sqrt_mul _ hb hb1
  have h4 := norm_real_le_sqrt_mul (Real.log (((5 : ℕ) : ℝ) / π)) hb hb1
  have h5 : ‖zetaPrimePowerSum b α - zetaPrimeSum b α‖ ≤ Real.sqrt (π / b) * K :=
    hD (fun _ => 1) (fun _ => by simp) α b hb hb1
  have h6 : ‖primePowerSum χ₅ b α - primeSum χ₅ b α‖ ≤ Real.sqrt (π / b) * K :=
    hD (coeff χ₅) (norm_coeff_le χ₅) α b hb hb1
  have hn := (norm_sub_le
      ((archTerm 0 b α + archTerm (parity χ₅) b α)
        + (-((Real.log π : ℝ) : ℂ) + ((Real.log (((5 : ℕ) : ℝ) / π) : ℝ) : ℂ)))
      ((zetaPrimePowerSum b α - zetaPrimeSum b α)
        + (primePowerSum χ₅ b α - primeSum χ₅ b α))).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))
      (norm_add_le _ _))
  have hD' : Real.sqrt (π / b) * (C₀ * (9 + 2 * α ^ 2) + C₁ * (9 + 2 * α ^ 2) + |Real.log π|
      + |Real.log (((5 : ℕ) : ℝ) / π)| + K + K)
      = Real.sqrt (π / b) * (C₀ * (9 + 2 * α ^ 2)) + Real.sqrt (π / b) * (C₁ * (9 + 2 * α ^ 2))
        + Real.sqrt (π / b) * |Real.log π| + Real.sqrt (π / b) * |Real.log (((5 : ℕ) : ℝ) / π)|
        + Real.sqrt (π / b) * K + Real.sqrt (π / b) * K := by ring
  show ‖arithSideK b α - (poleTerm b α - primeSumK b α)‖ ≤ _
  rw [e, hD']
  linarith

end LGauss

end
