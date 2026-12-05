import LGauss.Abstract
import Zeta23.ThmE.MainChi
import Zeta23.ThmE.LocalCountChi
import Zeta23.ThmE.GammaFactsChiProof
import Zeta23.ThmE.EFLitChi

/-!
# Gaussian explicit formula and Gaussian criteria for a primitive Dirichlet L-function

`χ` is a primitive Dirichlet character modulo `q > 1`, `κ = parity χ ∈ {0, 1}`,
`gauss b α u = exp (−b u² − i α u)` and `gaussHat b α z = ∫ gauss b α u · e^{izu} du`.

* `gaussian_explicit_formula` : for `b > 0` and real `α`,
  `∑_ρ m_ρ gaussHat b α (γ_ρ) = archTerm κ b α + log (q/π) − primePowerSum χ b α`,
  the sum over the zeros `ρ` of `L(s, χ)` with `0 < Re ρ < 1`, `γ_ρ = (ρ − 1/2)/i`, `m_ρ` the
  multiplicity. The sums and the integral converge absolutely (`summable_zero_sum`,
  `summable_primePowerSum`, `integrable_archTerm`).
* `zeros_stripFamily` : the ordinates, listed with multiplicity, form a
  `AbstractGaussianCriterion.StripFamily`.
* `GRH χ` : every zero of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`.
* `GRH_iff_arithSide_nonneg` : sign criterion.
* `twoPoint_of_GRH`, `GRH_of_twoPoint`, `GRH_iff_twoPoint` : two-point criterion.
* `GRH_iff_arithSide_bound`, `GRH_iff_primePowerSum_bound`, `GRH_iff_primeSum_bound` :
  `O(b^{-1/2})` criterion for the arithmetic side, for the twisted sum over prime powers, and
  for the twisted sum over primes.

The compactly supported explicit formula is `Zeta23.ThmE.EF_lit_chi_L`; the Gaussian is reached
through `LGauss.gaussian_formula`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace LGauss

open GaussianTest Zeta23 Zeta23.ThmE

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## The archimedean weight -/

/-- `Re ψ(1/4 + κ/2 + i r/2)`, `ψ = Γ'/Γ`. -/
def digammaWeight (κ : ℕ) (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re

/-- `Re ψ(1/4 + κ/2 + i r/2) + log (q/π)`: the weight in `Zeta23.ThmE.literatureRHSchi`. -/
def wChi (κ q : ℕ) (r : ℝ) : ℝ := digammaWeight κ r + Real.log (q / π)

lemma wChi_eq_muq (κ q : ℕ) : wChi κ q = fun r => 2 * π * muq κ q r := by
  funext r
  unfold wChi digammaWeight muq
  field_simp
  ring

lemma continuous_wChi (κ q : ℕ) : Continuous (wChi κ q) := by
  rw [wChi_eq_muq]
  exact continuous_const.mul (GammaChi.muq_smooth κ q).continuous

lemma wChi_bound {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |wChi κ q r| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ) := by
  obtain ⟨K₂, hK₂, h⟩ := abs_muq_le_of_gammaFactsChi (GammaChi.gammaFactsChi hκ hq) hq
  refine ⟨2 * π * K₂, by positivity, fun r => ?_⟩
  rw [wChi_eq_muq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |muq κ q r| ≤ 2 * π * (K₂ * (1 + |r|) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h r) (by positivity)
    _ = _ := by ring

lemma one_le_weight (r : ℝ) : (1 : ℝ) ≤ (1 + |r|) ^ (1 / 2 : ℝ) :=
  Real.one_le_rpow (by linarith [abs_nonneg r]) (by norm_num)

lemma continuous_digammaWeight (κ : ℕ) : Continuous (digammaWeight κ) := by
  have h : digammaWeight κ = fun r => wChi κ 1 r - Real.log ((1 : ℕ) / π) := by
    funext r; unfold wChi; ring
  rw [h]
  exact (continuous_wChi κ 1).sub continuous_const

lemma digammaWeight_bound {κ : ℕ} (hκ : κ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, |digammaWeight κ r| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, h⟩ := wChi_bound hκ (le_refl 1)
  refine ⟨K + |Real.log ((1 : ℕ) / π)|, by positivity, fun r => ?_⟩
  have e : digammaWeight κ r = wChi κ 1 r - Real.log ((1 : ℕ) / π) := by unfold wChi; ring
  rw [e, add_mul]
  refine (abs_sub _ _).trans (add_le_add (h r) ?_)
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_weight r)

/-! ## The terms of the arithmetic side -/

variable {q : ℕ} [NeZero q]

/-- The archimedean term `(1/2π) ∫ gaussHat b α r · Re ψ(1/4 + κ/2 + i r/2) dr`. -/
def archTerm (κ : ℕ) (b α : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ r : ℝ, gaussHat b α r * (digammaWeight κ r : ℂ)

/-- The twisted sum over prime powers
`∑ₙ Λ(n) n^{-1/2} (χ(n) g(log n) + conj χ(n) g(−log n))`, `g = gauss b α`. -/
def primePowerSum (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  twSum (fun n => Λ n) (coeff χ) (gauss b α)

/-- The twisted sum over primes
`∑_p log p · p^{-1/2} (χ(p) g(log p) + conj χ(p) g(−log p))`, `g = gauss b α`. -/
def primeSum (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  twSum FleetPrimeOnlyRH.thetaW (coeff χ) (gauss b α)

/-- The arithmetic side: archimedean term + conductor term − twisted prime-power sum. -/
def arithSide (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  archTerm (parity χ) b α + ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) - primePowerSum χ b α

omit [NeZero q] in
lemma primePowerSum_eq (χ : DirichletCharacter ℂ q) (b α : ℝ) :
    primePowerSum χ b α = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
      * (χ (n : ZMod q) * gauss b α (Real.log n)
        + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n)) := rfl

omit [NeZero q] in
lemma primeSum_eq (χ : DirichletCharacter ℂ q) (b α : ℝ) :
    primeSum χ b α = ∑' n : ℕ, (((if n.Prime then Real.log n else 0) / Real.sqrt n : ℝ) : ℂ)
      * (χ (n : ZMod q) * gauss b α (Real.log n)
        + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n)) := rfl

omit [NeZero q] in
lemma norm_coeff_le (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖coeff χ n‖ ≤ 1 :=
  χ.norm_le_one _

omit [NeZero q] in
lemma parity_le_one (χ : DirichletCharacter ℂ q) : parity χ ≤ 1 := by
  unfold parity; split_ifs <;> norm_num

/-- The archimedean integrand is integrable. -/
theorem integrable_archTerm {κ : ℕ} (hκ : κ ≤ 1) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Integrable (fun r : ℝ => gaussHat b α r * (digammaWeight κ r : ℂ)) := by
  obtain ⟨K, hK, h⟩ := digammaWeight_bound hκ
  exact (tendsto_arch (continuous_digammaWeight κ) hK h hb α).1

lemma integrable_gaussHat {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Integrable (fun r : ℝ => gaussHat b α (r : ℂ)) := by
  have h := (tendsto_arch (w := fun _ => (1 : ℝ)) continuous_const zero_le_one
    (fun r => by rw [abs_one, one_mul]; exact one_le_weight r) hb α).1
  simpa using h

/-- The arithmetic side `rhsOf p c (wChi κ q)` at the Gaussian, split into the pole term, the
archimedean term, the conductor term `log (q/π)` and the prime-power sum. -/
lemma rhsOf_wChi {κ : ℕ} (hκ : κ ≤ 1) (q : ℕ) (p : ℂ) (c : ℕ → ℂ) {b : ℝ} (hb : 0 < b)
    (α : ℝ) :
    rhsOf p c (wChi κ q) (gauss b α)
      = p * (gaussHat b α (I / 2) + gaussHat b α (-I / 2)) + archTerm κ b α
        + ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) - twSum (fun n => Λ n) c (gauss b α) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpt : ∀ r : ℝ, gaussHat b α (r : ℂ) * ((wChi κ q r : ℝ) : ℂ)
      = gaussHat b α (r : ℂ) * (digammaWeight κ r : ℂ)
        + ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) * gaussHat b α (r : ℂ) := by
    intro r; unfold wChi; push_cast; ring
  have hsplit : ∫ r : ℝ, gaussHat b α (r : ℂ) * ((wChi κ q r : ℝ) : ℂ)
      = (∫ r : ℝ, gaussHat b α (r : ℂ) * (digammaWeight κ r : ℂ))
        + ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) * (2 * π) := by
    simp_rw [hpt]
    rw [integral_add (integrable_archTerm hκ hb α) ((integrable_gaussHat hb α).const_mul _),
      integral_const_mul, integral_gaussHat hb]
  have e : (1 / (2 * π) : ℂ) * (((Real.log ((q : ℝ) / π) : ℝ) : ℂ) * (2 * π))
      = ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) := by field_simp
  show p * (gaussHat b α (I / 2) + gaussHat b α (-I / 2)) - twSum (fun n => Λ n) c (gauss b α)
      + (1 / (2 * π) : ℂ) * ∫ r : ℝ, gaussHat b α (r : ℂ) * ((wChi κ q r : ℝ) : ℂ) = _
  rw [hsplit]
  unfold archTerm
  linear_combination e

/-! ## The zeros -/

variable {χ : DirichletCharacter ℂ q}

/-- `∑_ρ m_ρ / (1 + |γ_ρ|²) < ∞` over the nontrivial zeros of `L(s, χ)`. -/
theorem summable_zeros (hq : 1 < q) (hprim : χ.IsPrimitive) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      ((LZeros (LSeam_of hq hprim)).mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi hq hprim
  exact WeilEF.zero_sum_inv_sq_gen (LZeros (LSeam_of hq hprim)) hA₀
    (fun t => by rw [LZeros_N]; exact hloc t)

lemma zeros_open (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ ∈ (LZeros (LSeam_of hq hprim)).carrier, 0 < ρ.re ∧ ρ.re < 1 :=
  fun _ hρ => ⟨hρ.2.1, hρ.2.2⟩

/-- **The ordinates of the nontrivial zeros of `L(s, χ)`, with multiplicity, form a
`StripFamily`**: they lie in `|Im| < 1/2` and `∑ 1/(1 + (Re γ)²) < ∞`. -/
theorem zeros_stripFamily (hq : 1 < q) (hprim : χ.IsPrimitive) :
    AbstractGaussianCriterion.StripFamily (ord (LZeros (LSeam_of hq hprim))) :=
  stripFamily _ (zeros_open hq hprim) (summable_zeros hq hprim)

/-! ## The Gaussian explicit formula -/

/-- The zero sum of the Gaussian converges absolutely. -/
theorem summable_zero_sum (hq : 1 < q) (hprim : χ.IsPrimitive) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ} =>
      (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)) :=
  (tendsto_zero_sum (LZeros (LSeam_of hq hprim)) (summable_zeros hq hprim) hb α).1

omit [NeZero q] in
/-- The twisted prime-power sum of the Gaussian converges absolutely. -/
theorem summable_primePowerSum (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun n : ℕ => ((Λ n / Real.sqrt n : ℝ) : ℂ)
      * (χ (n : ZMod q) * gauss b α (Real.log n)
        + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n))) :=
  (tendsto_prime_sum (coeff χ) (norm_coeff_le χ) hb α).1

/-- **Gaussian explicit formula for `L(s, χ)`**, `χ` primitive modulo `q > 1`, `b > 0`, `α` real:
the sum of `gaussHat b α` over the ordinates of the nontrivial zeros (with multiplicity) equals
the archimedean term plus `log (q/π)` minus the twisted prime-power sum. -/
theorem gaussian_explicit_formula (hq : 1 < q) (hprim : χ.IsPrimitive) {b : ℝ} (hb : 0 < b)
    (α : ℝ) :
    ∑' ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ}, (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)
      = arithSide χ b α := by
  obtain ⟨K, hK, hwb⟩ := wChi_bound (parity_le_one χ) hq.le
  have h := gaussian_formula (LZeros (LSeam_of hq hprim)) (summable_zeros hq hprim)
    (norm_coeff_le χ) (continuous_wChi (parity χ) q) hK hwb 0 (fun k hk hkc => ?_) hb α
  · rw [rhsOf_wChi (parity_le_one χ) q 0 (coeff χ) hb α, zero_mul, zero_add] at h
    exact h
  · rw [(EF_lit_chi_L hq hprim k hk hkc).2]
    unfold literatureRHSchi rhsOf twSum wChi digammaWeight
    ring

/-! ## GRH for one character -/

/-- **GRH for `L(s, χ)`**: every zero with `0 < Re s < 1` has `Re s = 1/2`. -/
def GRH (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ s : ℂ, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

lemma GRH_iff_onLine (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ ρ ∈ (LZeros (LSeam_of hq hprim)).carrier, ρ.re = 1 / 2 :=
  ⟨fun h ρ hρ => h ρ hρ.1 hρ.2.1 hρ.2.2, fun h s hs h0 h1 => h s ⟨hs, h0, h1⟩⟩

/-- `GRH χ` iff every ordinate of the zero family is real. -/
theorem GRH_iff_im_eq_zero (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ x : Idx (LZeros (LSeam_of hq hprim)), (ord (LZeros (LSeam_of hq hprim)) x).im = 0 :=
  (GRH_iff_onLine hq hprim).trans (onLine_iff_im_eq_zero _)

/-! ## Criterion (i): sign -/

/-- **Gaussian sign criterion for `L(s, χ)`.** -/
theorem GRH_iff_arithSide_nonneg (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (arithSide χ b α).re :=
  (GRH_iff_onLine hq hprim).trans
    (onLine_iff_nonneg _ (zeros_open hq hprim) (summable_zeros hq hprim)
      (fun _ hb α => gaussian_explicit_formula hq hprim hb α))

/-! ## Criterion (iii): two-point form -/

/-- Under `GRH χ` the two-point inequality holds for every `b > 0`, `α`, `h`. -/
theorem twoPoint_of_GRH (hq : 1 < q) (hprim : χ.IsPrimitive) (hG : GRH χ) {b : ℝ} (hb : 0 < b)
    (α h : ℝ) :
    (arithSide χ b (α + h)).re ^ 2
      ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re :=
  twoPoint_of_onLine _ (zeros_open hq hprim) (summable_zeros hq hprim)
    (fun _ hb α => gaussian_explicit_formula hq hprim hb α)
    ((GRH_iff_onLine hq hprim).mp hG) hb α h

/-- The two-point inequality for all `0 < b ≤ 1`, `α`, `h`, with one positive value of the
arithmetic side at each width, implies `GRH χ`. -/
theorem GRH_of_twoPoint (hq : 1 < q) (hprim : χ.IsPrimitive)
    (hlc : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSide χ b α₀).re) :
    GRH χ :=
  (GRH_iff_onLine hq hprim).mpr
    (onLine_of_twoPoint _ (zeros_open hq hprim) (summable_zeros hq hprim)
      (fun _ hb α => gaussian_explicit_formula hq hprim hb α) hlc hseed)

/-- **Two-point criterion for `L(s, χ)`**, given one positive value of the arithmetic side at
each width `0 < b ≤ 1`. -/
theorem GRH_iff_twoPoint (hq : 1 < q) (hprim : χ.IsPrimitive)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSide χ b α₀).re) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re :=
  ⟨fun hG _ hb _ α h => twoPoint_of_GRH hq hprim hG hb α h,
    fun hlc => GRH_of_twoPoint hq hprim hlc hseed⟩

/-! ## Criterion (ii): `O(b^{-1/2})` -/

/-- **`O(b^{-1/2})` criterion for the arithmetic side.** -/
theorem GRH_iff_arithSide_bound (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖arithSide χ b α‖ ≤ Real.sqrt (π / b) * C :=
  (GRH_iff_onLine hq hprim).trans
    (onLine_iff_norm_le _ (zeros_open hq hprim) (summable_zeros hq hprim)
      (fun _ hb α => gaussian_explicit_formula hq hprim hb α))

/-- Two families that differ by `O(b^{-1/2})` are `O(b^{-1/2})` together. -/
lemma bound_iff_of_sub_le {F G : ℝ → ℂ} {D : ℝ}
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 → ‖F b - G b‖ ≤ Real.sqrt (π / b) * D) :
    (∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ‖F b‖ ≤ Real.sqrt (π / b) * C) ↔
      ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ‖G b‖ ≤ Real.sqrt (π / b) * C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + D, fun b hb hb1 => ?_⟩
    have e : G b = F b - (F b - G b) := by ring
    rw [e, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hC b hb hb1) (h b hb hb1))
  · rintro ⟨C, hC⟩
    refine ⟨C + D, fun b hb hb1 => ?_⟩
    have e : F b = G b + (F b - G b) := by ring
    rw [e, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hC b hb hb1) (h b hb hb1))

lemma one_le_sqrt_pi_div {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : 1 ≤ Real.sqrt (π / b) := by
  rw [Real.one_le_sqrt, one_le_div hb]
  linarith [Real.pi_gt_three]

/-- **Bound for the archimedean term**: `‖archTerm κ b α‖ ≤ √(π/b) · C (9 + 2α²)` for
`0 < b ≤ 1`. -/
theorem norm_archTerm_le {κ : ℕ} (hκ : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α b : ℝ), 0 < b → b ≤ 1 →
      ‖archTerm κ b α‖ ≤ Real.sqrt (π / b) * (C * (9 + 2 * α ^ 2)) := by
  obtain ⟨K, hK, hwb⟩ := digammaWeight_bound hκ
  obtain ⟨C, hC, h⟩ := norm_arch_le hK hwb
  refine ⟨‖(1 / (2 * π) : ℂ)‖ * C, by positivity, fun α b hb hb1 => ?_⟩
  unfold archTerm
  rw [norm_mul]
  calc ‖(1 / (2 * π) : ℂ)‖ * ‖∫ r : ℝ, gaussHat b α r * (digammaWeight κ r : ℂ)‖
      ≤ ‖(1 / (2 * π) : ℂ)‖ * (Real.sqrt (π / b) * (C * (9 + 2 * α ^ 2))) :=
        mul_le_mul_of_nonneg_left (h α b hb hb1) (norm_nonneg _)
    _ = _ := by ring

/-- **`O(b^{-1/2})` criterion for the twisted prime-power sum.** -/
theorem GRH_iff_primePowerSum_bound (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primePowerSum χ b α‖ ≤ Real.sqrt (π / b) * C := by
  obtain ⟨C₁, hC₁, hA⟩ := norm_archTerm_le (parity_le_one χ)
  rw [GRH_iff_arithSide_bound hq hprim]
  refine forall_congr' (fun α => ?_)
  have key := bound_iff_of_sub_le (F := fun b => arithSide χ b α)
    (G := fun b => -primePowerSum χ b α)
    (D := C₁ * (9 + 2 * α ^ 2) + |Real.log ((q : ℝ) / π)|) (fun b hb hb1 => by
      have e : arithSide χ b α - -primePowerSum χ b α
          = archTerm (parity χ) b α + ((Real.log ((q : ℝ) / π) : ℝ) : ℂ) := by
        unfold arithSide; ring
      rw [e, mul_add]
      refine (norm_add_le _ _).trans (add_le_add (hA α b hb hb1) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_sqrt_pi_div hb hb1))
  simpa only [norm_neg] using key

/-- **`O(b^{-1/2})` criterion over primes for `L(s, χ)`**: `GRH χ` iff for every `α` the twisted
sum over primes is bounded by `√(π/b) · C` on `0 < b ≤ 1`. -/
theorem GRH_iff_primeSum_bound (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primeSum χ b α‖ ≤ Real.sqrt (π / b) * C := by
  obtain ⟨K, hK, hD⟩ := norm_twSum_sub_le
  rw [GRH_iff_primePowerSum_bound hq hprim]
  refine forall_congr' (fun α => ?_)
  exact bound_iff_of_sub_le (F := fun b => primePowerSum χ b α) (G := fun b => primeSum χ b α)
    (D := K) (fun b hb hb1 => hD (coeff χ) (norm_coeff_le χ) α b hb hb1)

end LGauss

end
