import GaussianTest
import PrimePowerBound
import Zeta23.WeilEF.Main
import Zeta23.ThmE.MainChi

/-!
# From compactly supported tests to Gaussian windows

The explicit formulas of `Zeta23` (`Zeta23.EF.EF_lit`, `Zeta23.ThmE.EF_lit_chi`) are stated for
compactly supported `C²` test functions `k`, with `h = paperFT k`. This file contains the limit
argument that extends each term to the Gaussian `gauss b α u = exp (−b u² − i α u)`, through the
cutoff family `gaussR R b α = cutoff R · gauss b α` of `GaussianTest` and `R → ∞`:

* `paperFT_gaussR`, `tendsto_paperFT_gaussR`, `exists_uniform_paperFT_gaussR` : the transform of
  the cutoff Gaussian, its limit `gaussHat b α z`, and the bound `M / (1 + (Re z)²)` on the strip
  `|Im z| ≤ 1/2`, uniform in `R ≥ 2`;
* `tendsto_zero_sum` : the sum over a zero configuration with `∑ m_ρ / (1 + |γ_ρ|²) < ∞`;
* `tendsto_prime_sum` : the twisted prime-power sum with coefficients of modulus `≤ 1`;
* `tendsto_arch` : the integral against a continuous weight `w` with `|w r| ≤ K (1 + |r|)^{1/2}`;
* `norm_arch_le` : that integral is bounded by `√(π/b) · C` for `0 < b ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace LGauss

open GaussianTest TestFunctions Zeta23

/-! ## The transform of the cutoff Gaussian -/

/-- `paperFT` of the Gaussian is `gaussHat` (the two are the same integral). -/
lemma paperFT_gauss (b α : ℝ) (z : ℂ) : paperFT (gauss b α) z = gaussHat b α z := rfl

lemma lt_abs_of_notMem_Icc {R u : ℝ} (hu : u ∉ Icc (-R) R) : R < |u| := by
  rw [mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · rw [not_le] at h
    exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
  · rw [not_le] at h
    exact lt_of_lt_of_le h (le_abs_self u)

lemma hasCompactSupport_gaussR {R : ℝ} (hR : 2 ≤ R) (b α : ℝ) :
    HasCompactSupport (gaussR R b α) :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    (fun u hu => gaussR_support hR b α u (lt_abs_of_notMem_Icc hu))

/-- For `R ≥ 2` the full-line transform of `gaussR R b α` is the transform over `[−R, R]`. -/
lemma paperFT_gaussR {R : ℝ} (hR : 2 ≤ R) (b α : ℝ) (z : ℂ) :
    paperFT (gaussR R b α) z = hfun R (gaussR R b α) z := by
  unfold paperFT hfun
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  rw [gaussR_support hR b α u (lt_abs_of_notMem_Icc hu), zero_mul]

/-- `paperFT (gaussR R b α) z → gaussHat b α z` as `R → ∞` in `ℕ`. -/
theorem tendsto_paperFT_gaussR {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) :
    Tendsto (fun R : ℕ => paperFT (gaussR R b α) z) atTop (𝓝 (gaussHat b α z)) := by
  apply (tendsto_gaussR_hfun hb α z).congr'
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact (paperFT_gaussR (by exact_mod_cast hR) b α z).symm

/-- `gaussR R b α u → gauss b α u` as `R → ∞` in `ℕ`. -/
lemma tendsto_gaussR_pt (b α u : ℝ) :
    Tendsto (fun R : ℕ => gaussR R b α u) atTop (𝓝 (gauss b α u)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * |u| + 2))] with n hn
  have h2 : (2 : ℝ) ≤ n := by linarith [abs_nonneg u]
  rw [gaussR_eq_of_small h2 b α u (by linarith)]

lemma norm_cexp_I_mul_le {t : ℂ} {c : ℝ} (hc : |t.im| ≤ c) (u : ℝ) :
    ‖Complex.exp (I * t * u)‖ ≤ Real.exp (c * |u|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (I * t * (u : ℂ)).re = -(t.im * u) := by simp
  rw [hre]
  calc -(t.im * u) ≤ |t.im * u| := neg_le_abs _
    _ = |t.im| * |u| := abs_mul _ _
    _ ≤ c * |u| := mul_le_mul_of_nonneg_right hc (abs_nonneg u)

/-- Zeroth-order bound: `‖hfun a g t‖ ≤ ∫ ‖g u‖ e^{c |u|} du` for `|Im t| ≤ c`. -/
lemma norm_hfun_le_weighted {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℂ} (hg : Continuous g) (t : ℂ) {c : ℝ}
    (hc : |t.im| ≤ c) :
    ‖hfun a g t‖ ≤ ∫ u in (-a)..a, ‖g u‖ * Real.exp (c * |u|) := by
  unfold hfun
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
  have hc1 : Continuous (fun u : ℝ => ‖g u * Complex.exp (I * t * u)‖) :=
    (hg.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).norm
  have hc2 : Continuous (fun u : ℝ => ‖g u‖ * Real.exp (c * |u|)) :=
    hg.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  apply intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)
  intro u _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_cexp_I_mul_le hc u) (norm_nonneg _)

/-- Monotonicity in the exponent of the weighted integral of a continuous function. -/
lemma weighted_integral_mono {a : ℝ} (ha : 0 ≤ a) {φ : ℝ → ℂ} (hφ : Continuous φ) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    ∫ u in (-a)..a, ‖φ u‖ * Real.exp (c₁ * |u|) ≤ ∫ u in (-a)..a, ‖φ u‖ * Real.exp (c₂ * |u|) := by
  have hcont : ∀ c : ℝ, Continuous (fun u : ℝ => ‖φ u‖ * Real.exp (c * |u|)) := fun c =>
    hφ.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  apply intervalIntegral.integral_mono_on (by linarith) ((hcont c₁).intervalIntegrable _ _)
    ((hcont c₂).intervalIntegrable _ _)
  intro u _
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (abs_nonneg u))) (norm_nonneg _)

/-- **Uniform bound on the strip.** There is `M` with
`‖paperFT (gaussR R b α) z‖ ≤ M / (1 + (Re z)²)` for all `R ≥ 2` and all `|Im z| ≤ 1/2`. -/
theorem exists_uniform_paperFT_gaussR {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 2 ≤ R → ∀ z : ℂ, |z.im| ≤ 1 / 2 →
      ‖paperFT (gaussR R b α) z‖ ≤ M / (1 + z.re ^ 2) := by
  obtain ⟨K₀, hK₀⟩ := gaussR_sup_uniform hb α (1 / 2) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := gaussR_weighted_uniform hb α (1 / 2) (by norm_num)
  refine ⟨|K₀| + |K₂|, by positivity, fun R hR z hz => ?_⟩
  rw [paperFT_gaussR hR]
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hT := gaussR_isTestFn hR b α
  have h0 : ‖hfun R (gaussR R b α) z‖ ≤ |K₀| :=
    (norm_hfun_le_weighted hR0 (continuous_gaussR R b α) z hz).trans
      ((hK₀ R hR).trans (le_abs_self _))
  have h2 : ‖hfun R (gaussR R b α) z‖ * z.re ^ 2 ≤ |K₂| := by
    by_cases hre : z.re = 0
    · have e : ‖hfun R (gaussR R b α) z‖ * z.re ^ 2 = 0 := by rw [hre]; ring
      rw [e]; exact abs_nonneg _
    · have hpos : 0 < z.re ^ 2 := by positivity
      have h := hfun_bound_weighted hT z hre
      rw [le_div_iff₀ hpos] at h
      exact h.trans ((weighted_integral_mono hR0 hT.continuous_deriv2 hz).trans
        ((hK₂ R hR).trans (le_abs_self _)))
  rw [le_div_iff₀ (by positivity)]
  calc ‖hfun R (gaussR R b α) z‖ * (1 + z.re ^ 2)
      = ‖hfun R (gaussR R b α) z‖ + ‖hfun R (gaussR R b α) z‖ * z.re ^ 2 := by ring
    _ ≤ |K₀| + |K₂| := add_le_add h0 h2

/-! ## The zero side -/

/-- **Zero side.** For a zero configuration with `∑ m_ρ / (1 + |γ_ρ|²) < ∞`, the Gaussian zero sum
is absolutely summable and is the limit of the zero sums of the cutoff Gaussians. -/
theorem tendsto_zero_sum (Z : ZeroConfig)
    (hZ : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ)) ∧
    Tendsto (fun R : ℕ => ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (gaussR R b α) (gammaOf ρ))
      atTop (𝓝 (∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ))) := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_paperFT_gaussR hb α
  have hbs : Summable (fun ρ : Z.carrier =>
      (5 / 4 * M) * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ)))) := hZ.mul_left _
  have him : ∀ ρ : Z.carrier, |(gammaOf (ρ : ℂ)).im| ≤ 1 / 2 := fun ρ =>
    WeilEF.abs_gammaOf_im_le (Z.strip ρ ρ.2)
  have hb1 : ∀ R : ℝ, 2 ≤ R → ∀ ρ : Z.carrier,
      ‖(Z.mult ρ : ℂ) * paperFT (gaussR R b α) (gammaOf ρ)‖
        ≤ (5 / 4 * M) * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
    intro R hR ρ
    rw [norm_mul, Complex.norm_natCast]
    have h1 := hM R hR (gammaOf ρ) (him ρ)
    have hns : 1 + Complex.normSq (gammaOf (ρ : ℂ)) ≤ 5 / 4 * (1 + (gammaOf (ρ : ℂ)).re ^ 2) := by
      rw [Complex.normSq_apply]
      have h2 : (gammaOf (ρ : ℂ)).im * (gammaOf (ρ : ℂ)).im ≤ 1 / 4 := by
        have := abs_le.mp (him ρ); nlinarith
      nlinarith [sq_nonneg (gammaOf (ρ : ℂ)).re]
    have hpos : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
      have := Complex.normSq_nonneg (gammaOf (ρ : ℂ)); linarith
    have h3 : M / (1 + (gammaOf (ρ : ℂ)).re ^ 2)
        ≤ 5 / 4 * M / (1 + Complex.normSq (gammaOf (ρ : ℂ))) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      have := mul_le_mul_of_nonneg_left hns hM0
      linarith
    calc (Z.mult ρ : ℝ) * ‖paperFT (gaussR R b α) (gammaOf ρ)‖
        ≤ (Z.mult ρ : ℝ) * (5 / 4 * M / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (Nat.cast_nonneg _)
      _ = (5 / 4 * M) * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by ring
  have hlim : ∀ ρ : Z.carrier,
      Tendsto (fun R : ℕ => (Z.mult ρ : ℂ) * paperFT (gaussR R b α) (gammaOf ρ)) atTop
        (𝓝 ((Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ))) :=
    fun ρ => (tendsto_paperFT_gaussR hb α _).const_mul _
  have hev : ∀ᶠ R : ℕ in atTop, ∀ ρ : Z.carrier,
      ‖(Z.mult ρ : ℂ) * paperFT (gaussR R b α) (gammaOf ρ)‖
        ≤ (5 / 4 * M) * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact hb1 R (by exact_mod_cast hR)
  refine ⟨?_, tendsto_tsum_of_dominated_convergence hbs hlim hev⟩
  refine Summable.of_norm_bounded hbs (fun ρ => ?_)
  refine le_of_tendsto (hlim ρ).norm ?_
  filter_upwards [hev] with R hR using hR ρ

/-! ## The prime side -/

/-- Termwise bound for the twisted prime-power sum: coefficients of modulus `≤ 1` and a test
function bounded by `e^{−b u²}` give the majorant `2 Λ(n) e^{−b log² n}`. -/
lemma norm_prime_term_le (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (b : ℝ) (k : ℝ → ℂ)
    (hk : ∀ u, ‖k u‖ ≤ Real.exp (-b * u ^ 2)) (n : ℕ) :
    ‖((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))‖
      ≤ 2 * GaussianTraceFormula.primeBound b n := by
  have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hdiv : ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ ArithmeticFunction.vonMangoldt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_le_self hΛ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hdiv0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
    div_nonneg hΛ (Real.sqrt_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiv0]
  have h1 : ‖c n * k (Real.log n)‖ ≤ Real.exp (-b * Real.log n ^ 2) := by
    rw [norm_mul]
    calc ‖c n‖ * ‖k (Real.log n)‖ ≤ 1 * Real.exp (-b * Real.log n ^ 2) :=
          mul_le_mul (hc n) (hk _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(starRingEnd ℂ) (c n) * k (-Real.log n)‖ ≤ Real.exp (-b * Real.log n ^ 2) := by
    rw [norm_mul, RCLike.norm_conj]
    have h := hk (-Real.log n)
    rw [neg_sq] at h
    calc ‖c n‖ * ‖k (-Real.log n)‖ ≤ 1 * Real.exp (-b * Real.log n ^ 2) :=
          mul_le_mul (hc n) h (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h3 := (norm_add_le (c n * k (Real.log n)) ((starRingEnd ℂ) (c n) * k (-Real.log n))).trans
    (add_le_add h1 h2)
  unfold GaussianTraceFormula.primeBound
  calc ArithmeticFunction.vonMangoldt n / Real.sqrt n
        * ‖c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n)‖
      ≤ ArithmeticFunction.vonMangoldt n
        * (Real.exp (-b * Real.log n ^ 2) + Real.exp (-b * Real.log n ^ 2)) :=
        mul_le_mul hdiv h3 (norm_nonneg _) hΛ
    _ = 2 * (ArithmeticFunction.vonMangoldt n * Real.exp (-b * Real.log n ^ 2)) := by ring

/-- **Prime side.** For coefficients of modulus `≤ 1` the twisted prime-power sum of the Gaussian
is absolutely summable and is the limit of the sums of the cutoff Gaussians. -/
theorem tendsto_prime_sum (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n))) ∧
    Tendsto (fun R : ℕ => ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gaussR R b α (Real.log n) + (starRingEnd ℂ) (c n) * gaussR R b α (-Real.log n)))
      atTop (𝓝 (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n)))) := by
  have hbs : Summable (fun n : ℕ => 2 * GaussianTraceFormula.primeBound b n) :=
    (GaussianTraceFormula.summable_primeBound hb).mul_left 2
  refine ⟨Summable.of_norm_bounded hbs
    (norm_prime_term_le c hc b _ (fun u => (norm_gauss b α u).le)), ?_⟩
  apply tendsto_tsum_of_dominated_convergence hbs
  · intro n
    exact (((tendsto_gaussR_pt b α _).const_mul _).add
      ((tendsto_gaussR_pt b α _).const_mul _)).const_mul _
  · exact Eventually.of_forall fun R n => norm_prime_term_le c hc b _ (norm_gaussR_le R b α) n

/-! ## The archimedean side -/

/-- The majorant `(1 + ‖r‖)^{-3/2}` is integrable on `ℝ`. -/
lemma integrable_majorant : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
  integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)

/-- `A ≤ M / (1 + r²)` and `|w| ≤ K (1 + |r|)^{1/2}` give `A |w| ≤ 2 M K (1 + |r|)^{-3/2}`. -/
lemma weight_majorant {M K A w r : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hA : A ≤ M / (1 + r ^ 2)) (hw : |w| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ)) :
    A * |w| ≤ 2 * M * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  have hx : 0 < 1 + |r| := by positivity
  have hsplit : (1 + |r|) ^ (1 / 2 : ℝ) = (1 + |r|) ^ (2 : ℕ) * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1; norm_num
  have hy : 0 ≤ (1 + |r|) ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hx _).le
  have hsq : (1 + |r|) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
  have hpos : 0 < 1 + r ^ 2 := by positivity
  calc A * |w| ≤ M / (1 + r ^ 2) * (K * (1 + |r|) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hA hw (abs_nonneg _) (div_nonneg hM hpos.le)
    _ = M * K * ((1 + |r|) ^ 2 / (1 + r ^ 2)) * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
        rw [hsplit]; ring
    _ ≤ M * K * 2 * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hy
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hK)
        rw [div_le_iff₀ hpos]; exact hsq
    _ = _ := by ring

lemma continuous_gaussHat_ofReal {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Continuous (fun r : ℝ => gaussHat b α (r : ℂ)) := by
  simp_rw [gaussHat_eq hb]
  fun_prop

/-- **Archimedean side.** For a continuous real weight `w` with `|w r| ≤ K (1 + |r|)^{1/2}`, the
function `r ↦ gaussHat b α r · w r` is integrable and its integral is the limit of the integrals
for the cutoff Gaussians. -/
theorem tendsto_arch {w : ℝ → ℝ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K)
    (hwb : ∀ r, |w r| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ)) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Integrable (fun r : ℝ => gaussHat b α r * (w r : ℂ)) ∧
    Tendsto (fun R : ℕ => ∫ r : ℝ, paperFT (gaussR R b α) r * (w r : ℂ)) atTop
      (𝓝 (∫ r : ℝ, gaussHat b α r * (w r : ℂ))) := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_paperFT_gaussR hb α
  have hwm : AEStronglyMeasurable (fun r : ℝ => (w r : ℂ)) :=
    (Complex.continuous_ofReal.comp hw).aestronglyMeasurable
  have hbi : Integrable (fun r : ℝ => 2 * M * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_majorant.const_mul _
  have hbd : ∀ R : ℝ, 2 ≤ R → ∀ r : ℝ,
      ‖paperFT (gaussR R b α) r * (w r : ℂ)‖ ≤ 2 * M * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) := by
    intro R hR r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := hM R hR (r : ℂ) (by rw [Complex.ofReal_im, abs_zero]; norm_num)
    rw [Complex.ofReal_re] at h
    exact weight_majorant hM0 hK h (hwb r)
  have hlim : ∀ r : ℝ, Tendsto (fun R : ℕ => paperFT (gaussR R b α) r * (w r : ℂ)) atTop
      (𝓝 (gaussHat b α r * (w r : ℂ))) :=
    fun r => (tendsto_paperFT_gaussR hb α _).mul_const _
  have hev : ∀ᶠ R : ℕ in atTop, ∀ r : ℝ,
      ‖paperFT (gaussR R b α) r * (w r : ℂ)‖ ≤ 2 * M * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact hbd R (by exact_mod_cast hR)
  have hmeas : ∀ᶠ R : ℕ in atTop,
      AEStronglyMeasurable (fun r : ℝ => paperFT (gaussR R b α) r * (w r : ℂ)) := by
    filter_upwards [eventually_ge_atTop 2] with R hR
    have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
    exact ((EF.integrable_paperFT_ofReal (EF.integrable_fourier_of_contDiff_two
      (gaussR_contDiff R b α 2) (hasCompactSupport_gaussR hR2 b α))).aestronglyMeasurable).mul hwm
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence _ hmeas
    (hev.mono fun R h => Eventually.of_forall h) hbi (Eventually.of_forall hlim)⟩
  refine hbi.mono' ((continuous_gaussHat_ofReal hb α).aestronglyMeasurable.mul hwm)
    (Eventually.of_forall fun r => ?_)
  refine le_of_tendsto (hlim r).norm ?_
  filter_upwards [hev] with R hR using hR r

/-- `e^{−x²/4} ≤ (9 + 2α²) / (1 + t²)` for `x = t − α` (as in the owner`s
`FleetPrimePoleBoundRH.exp_quarter_le`). -/
lemma exp_quarter_le (x α t : ℝ) (hx : x = t - α) :
    Real.exp (-x ^ 2 / 4) ≤ (9 + 2 * α ^ 2) / (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hE : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by
    have := Real.add_one_le_exp (x ^ 2 / 4); linarith
  have hE1 : 1 ≤ Real.exp (x ^ 2 / 4) := by nlinarith [sq_nonneg x]
  have ht : t ^ 2 ≤ 2 * x ^ 2 + 2 * α ^ 2 := by
    subst hx; nlinarith [sq_nonneg (t + α), sq_nonneg (t - 2 * α)]
  rw [le_div_iff₀ hpos, show -x ^ 2 / 4 = -(x ^ 2 / 4) by ring, Real.exp_neg]
  rw [← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg α, Real.exp_pos (x ^ 2 / 4)]

/-- On the real line, for `0 < b ≤ 1`: `‖gaussHat b α t‖ ≤ √(π/b) (9 + 2α²) / (1 + t²)`. -/
theorem norm_gaussHat_real_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (α t : ℝ) :
    ‖gaussHat b α (t : ℂ)‖ ≤ (Real.sqrt (π / b) * (9 + 2 * α ^ 2)) / (1 + t ^ 2) := by
  rw [norm_gaussHat hb]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine le_trans ?_ (exp_quarter_le (t - α) α t rfl)
  apply Real.exp_le_exp.mpr
  have h4 : 0 < 4 * b := by positivity
  rw [show ((0 : ℝ) ^ 2 - (t - α) ^ 2) / (4 * b) = -((t - α) ^ 2 / (4 * b)) by ring,
    show -(t - α) ^ 2 / 4 = -((t - α) ^ 2 / 4) by ring, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) h4 (by linarith)

/-- **Bound for the archimedean integral.** For a real weight `w` with
`|w r| ≤ K (1 + |r|)^{1/2}` there is `C ≥ 0` with
`‖∫ gaussHat b α r · w r dr‖ ≤ √(π/b) · C (9 + 2α²)` for all `α` and `0 < b ≤ 1`. -/
theorem norm_arch_le {w : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hwb : ∀ r, |w r| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α b : ℝ), 0 < b → b ≤ 1 →
      ‖∫ r : ℝ, gaussHat b α r * (w r : ℂ)‖ ≤ Real.sqrt (π / b) * (C * (9 + 2 * α ^ 2)) := by
  refine ⟨2 * K * ∫ r : ℝ, (1 + ‖r‖) ^ (-(3 / 2 : ℝ)),
    mul_nonneg (by positivity) (integral_nonneg fun r => by positivity), fun α b hb hb1 => ?_⟩
  have hM0 : 0 ≤ Real.sqrt (π / b) * (9 + 2 * α ^ 2) := by positivity
  have hbi : Integrable (fun r : ℝ =>
      2 * (Real.sqrt (π / b) * (9 + 2 * α ^ 2)) * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_majorant.const_mul _
  have hpt : ∀ r : ℝ, ‖gaussHat b α (r : ℂ) * (w r : ℂ)‖
      ≤ 2 * (Real.sqrt (π / b) * (9 + 2 * α ^ 2)) * K * (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) := by
    intro r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact weight_majorant hM0 hK (norm_gaussHat_real_le hb hb1 α r) (hwb r)
  have h := norm_integral_le_of_norm_le hbi (Eventually.of_forall hpt)
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

end LGauss

end
