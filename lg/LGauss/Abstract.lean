import LGauss.Limit
import AbstractGaussianCriterion

/-!
# Gaussian explicit formula and criteria for a zero configuration

`Z` is a `Zeta23.ZeroConfig` (a set of points of the critical strip with multiplicities).

* `rhsOf p c w k` : the arithmetic side
  `p (h(i/2) + h(−i/2)) − ∑ₙ Λ(n) n^{-1/2} (c(n) k(log n) + conj c(n) k(−log n))
  + (1/2π) ∫ h(r) w(r) dr`, `h = paperFT k`.
* `gaussian_formula` : if `∑_ρ m_ρ h(γ_ρ) = rhsOf p c w k` for all compactly supported `C²` tests
  `k`, then the same identity holds for `k = gauss b α`, `b > 0`.
* `Idx Z`, `ord Z` : the points `γ_ρ` listed with multiplicity; `stripFamily` : they form an
  `AbstractGaussianCriterion.StripFamily`; `tsum_idx_gaussHat` : the trace over `Idx Z` is
  `∑_ρ m_ρ gaussHat b α (γ_ρ)`.
* `onLine_iff_nonneg`, `onLine_iff_twoPoint`, `onLine_iff_norm_le` : the three criteria of
  `AbstractGaussianCriterion` for `Z`, stated with any function `A b α` equal to the trace.
* `norm_twSum_sub_le` : dropping the proper prime powers from the twisted sum costs
  `O(b^{-1/2})`.
* `integral_gaussHat` : `∫ gaussHat b α r dr = 2π`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace LGauss

open GaussianTest Zeta23

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## The arithmetic side -/

/-- The twisted two-sided sum `∑ₙ a(n) n^{-1/2} (c(n) k(log n) + conj c(n) k(−log n))`. -/
def twSum (a : ℕ → ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((a n / Real.sqrt n : ℝ) : ℂ)
    * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))

/-- The arithmetic side of the explicit formula with pole coefficient `p`, coefficients `c` and
archimedean weight `w`, for the test function `k`. -/
def rhsOf (p : ℂ) (c : ℕ → ℂ) (w : ℝ → ℝ) (k : ℝ → ℂ) : ℂ :=
  p * (paperFT k (I / 2) + paperFT k (-I / 2)) - twSum (fun n => Λ n) c k
    + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * (w r : ℂ)

/-- **Gaussian explicit formula from the compactly supported one.** -/
theorem gaussian_formula (Z : ZeroConfig)
    (hZ : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {w : ℝ → ℝ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K)
    (hwb : ∀ r, |w r| ≤ K * (1 + |r|) ^ (1 / 2 : ℝ)) (p : ℂ)
    (hEF : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
      ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = rhsOf p c w k)
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ) = rhsOf p c w (gauss b α) := by
  have hz := (tendsto_zero_sum Z hZ hb α).2
  have hp := (tendsto_prime_sum c hc hb α).2
  have ha := (tendsto_arch hw hK hwb hb α).2
  have hpole := ((tendsto_paperFT_gaussR hb α (I / 2)).add
    (tendsto_paperFT_gaussR hb α (-I / 2))).const_mul p
  have hr : Tendsto (fun R : ℕ => rhsOf p c w (gaussR R b α)) atTop
      (𝓝 (rhsOf p c w (gauss b α))) := (hpole.sub hp).add (ha.const_mul _)
  refine tendsto_nhds_unique (hz.congr' ?_) hr
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact hEF _ (gaussR_contDiff R b α 2) (hasCompactSupport_gaussR (by exact_mod_cast hR) b α)

/-! ## The points listed with multiplicity -/

/-- Index type listing each point of `Z` as often as its multiplicity. -/
abbrev Idx (Z : ZeroConfig) : Type := Σ ρ : Z.carrier, Fin (Z.mult ρ)

/-- The ordinate `γ_ρ = (ρ − 1/2)/i` of an indexed point. -/
def ord (Z : ZeroConfig) (x : Idx Z) : ℂ := gammaOf (x.1 : ℂ)

lemma summable_idx_real (Z : ZeroConfig) {g : ℂ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * g ρ)) :
    Summable (fun x : Idx Z => g (x.1 : ℂ)) := by
  rw [summable_sigma_of_nonneg (fun x => hg _)]
  refine ⟨fun ρ => (hasSum_fintype _).summable, hs.congr (fun ρ => ?_)⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma summable_idx (Z : ZeroConfig) (f : ℂ → ℂ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖f ρ‖)) :
    Summable (fun x : Idx Z => f (x.1 : ℂ)) :=
  Summable.of_norm (summable_idx_real Z (g := fun z => ‖f z‖) (fun _ => norm_nonneg _) hs)

lemma tsum_idx (Z : ZeroConfig) (f : ℂ → ℂ)
    (hs : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ‖f ρ‖)) :
    ∑' x : Idx Z, f (x.1 : ℂ) = ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * f ρ := by
  rw [Summable.tsum_sigma' (fun ρ => (hasSum_fintype _).summable) (summable_idx Z f hs)]
  refine tsum_congr (fun ρ => ?_)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The ordinates of a zero configuration in the open strip with `∑ m_ρ / (1 + |γ_ρ|²) < ∞` form
a `StripFamily`. -/
theorem stripFamily (Z : ZeroConfig) (hopen : ∀ ρ ∈ Z.carrier, 0 < ρ.re ∧ ρ.re < 1)
    (hZ : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ)))) :
    AbstractGaussianCriterion.StripFamily (ord Z) := by
  refine ⟨fun x => WeilEF.abs_gammaOf_im_lt (hopen x.1 x.1.2), ?_⟩
  have h1 : Summable (fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) * (1 / (1 + (gammaOf (ρ : ℂ)).re ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_) (hZ.mul_left (5 / 4))
    have him := abs_lt.mp (WeilEF.abs_gammaOf_im_lt (hopen ρ ρ.2))
    have hns : 1 + Complex.normSq (gammaOf (ρ : ℂ)) ≤ 5 / 4 * (1 + (gammaOf (ρ : ℂ)).re ^ 2) := by
      rw [Complex.normSq_apply]
      have h2 : (gammaOf (ρ : ℂ)).im * (gammaOf (ρ : ℂ)).im ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (gammaOf (ρ : ℂ)).re]
    have hpos : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
      have := Complex.normSq_nonneg (gammaOf (ρ : ℂ)); linarith
    have hm : (0 : ℝ) ≤ Z.mult ρ := Nat.cast_nonneg _
    have h3 : 1 / (1 + (gammaOf (ρ : ℂ)).re ^ 2)
        ≤ 5 / 4 * (1 / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hpos]
      linarith
    calc (Z.mult ρ : ℝ) * (1 / (1 + (gammaOf (ρ : ℂ)).re ^ 2))
        ≤ (Z.mult ρ : ℝ) * (5 / 4 * (1 / (1 + Complex.normSq (gammaOf (ρ : ℂ))))) :=
          mul_le_mul_of_nonneg_left h3 hm
      _ = 5 / 4 * ((Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by ring
  exact summable_idx_real Z (g := fun z => 1 / (1 + (gammaOf z).re ^ 2))
    (fun z => by positivity) h1

/-- All points of `Z` lie on the line `Re = 1/2` iff all indexed ordinates are real. -/
theorem onLine_iff_im_eq_zero (Z : ZeroConfig) :
    (∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) ↔ ∀ x : Idx Z, (ord Z x).im = 0 := by
  constructor
  · intro h x
    unfold ord
    rw [WeilEF.gammaOf_im, h x.1 x.1.2]; ring
  · intro h ρ hρ
    have h1 := h ⟨⟨ρ, hρ⟩, ⟨0, Z.one_le_mult ρ hρ⟩⟩
    unfold ord at h1
    rw [WeilEF.gammaOf_im] at h1
    simp only at h1
    linarith

/-- The trace over the indexed points is `∑_ρ m_ρ gaussHat b α (γ_ρ)`. -/
theorem tsum_idx_gaussHat (Z : ZeroConfig)
    (hZ : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' x : Idx Z, gaussHat b α (ord Z x)
      = ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ) := by
  refine tsum_idx Z (fun z => gaussHat b α (gammaOf z)) ?_
  refine ((tendsto_zero_sum Z hZ hb α).1.norm).congr (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]

/-! ## The three criteria for a zero configuration -/

section criteria

variable (Z : ZeroConfig) (hopen : ∀ ρ ∈ Z.carrier, 0 < ρ.re ∧ ρ.re < 1)
  (hZ : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))
  {A : ℝ → ℝ → ℂ}
  (hA : ∀ b : ℝ, 0 < b → ∀ α : ℝ,
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * gaussHat b α (gammaOf ρ) = A b α)

include hopen hZ hA

omit hopen in
lemma Rb_eq {b : ℝ} (hb : 0 < b) (α : ℝ) :
    AbstractGaussianCriterion.Rb (ord Z) b α = (A b α).re := by
  unfold AbstractGaussianCriterion.Rb
  rw [tsum_idx_gaussHat Z hZ hb α, hA b hb α]

/-- **Sign criterion.** -/
theorem onLine_iff_nonneg :
    (∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) ↔
      ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (A b α).re := by
  rw [onLine_iff_im_eq_zero,
    AbstractGaussianCriterion.im_eq_zero_iff_Rb_nonneg (stripFamily Z hopen hZ)]
  refine forall_congr' (fun b => forall_congr' (fun hb => forall_congr' (fun _ =>
    forall_congr' (fun α => ?_))))
  rw [Rb_eq Z hZ hA hb α]

/-- **Two-point inequality from the line condition.** -/
theorem twoPoint_of_onLine (h : ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) {b : ℝ} (hb : 0 < b)
    (α s : ℝ) :
    (A b (α + s)).re ^ 2 ≤ Real.exp (s ^ 2 / (2 * b)) * (A b α).re * (A b (α + 2 * s)).re := by
  rw [← Rb_eq Z hZ hA hb, ← Rb_eq Z hZ hA hb, ← Rb_eq Z hZ hA hb]
  exact AbstractGaussianCriterion.twoPoint_of_im_eq_zero (stripFamily Z hopen hZ)
    ((onLine_iff_im_eq_zero Z).mp h) hb α s

/-- **Line condition from the two-point inequality and one positive value per width.** -/
theorem onLine_of_twoPoint
    (hlc : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α s : ℝ,
      (A b (α + s)).re ^ 2 ≤ Real.exp (s ^ 2 / (2 * b)) * (A b α).re * (A b (α + 2 * s)).re)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (A b α₀).re) :
    ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2 := by
  refine (onLine_iff_im_eq_zero Z).mpr
    (AbstractGaussianCriterion.im_eq_zero_of_twoPoint (stripFamily Z hopen hZ) ?_ ?_)
  · intro b hb hb1 α s
    rw [Rb_eq Z hZ hA hb, Rb_eq Z hZ hA hb, Rb_eq Z hZ hA hb]
    exact hlc b hb hb1 α s
  · intro b hb hb1
    obtain ⟨α₀, hα₀⟩ := hseed b hb hb1
    exact ⟨α₀, by rw [Rb_eq Z hZ hA hb]; exact hα₀⟩

/-- **Two-point criterion**, given one positive value per width. -/
theorem onLine_iff_twoPoint
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (A b α₀).re) :
    (∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α s : ℝ,
      (A b (α + s)).re ^ 2 ≤ Real.exp (s ^ 2 / (2 * b)) * (A b α).re * (A b (α + 2 * s)).re :=
  ⟨fun h _ hb _ α s => twoPoint_of_onLine Z hopen hZ hA h hb α s,
    fun hlc => onLine_of_twoPoint Z hopen hZ hA hlc hseed⟩

/-- **`O(b^{-1/2})` criterion.** -/
theorem onLine_iff_norm_le :
    (∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖A b α‖ ≤ Real.sqrt (π / b) * C := by
  rw [onLine_iff_im_eq_zero,
    AbstractGaussianCriterion.im_eq_zero_iff_trace_bound (stripFamily Z hopen hZ)]
  refine forall_congr' (fun α => exists_congr (fun C => forall_congr' (fun b =>
    forall_congr' (fun hb => forall_congr' (fun _ => ?_)))))
  rw [tsum_idx_gaussHat Z hZ hb α, hA b hb α]

end criteria

/-! ## Dropping the proper prime powers -/

lemma abs_vonMangoldt_le (n : ℕ) : |Λ n| ≤ Λ n := by
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

open FleetPrimeOnlyRH in
lemma abs_thetaW_le (n : ℕ) : |thetaW n| ≤ Λ n := by
  rw [abs_of_nonneg (thetaW_nonneg n)]; exact thetaW_le_vonMangoldt n

open FleetPrimeOnlyRH in
lemma abs_rW_le (n : ℕ) : |rW n| ≤ Λ n := by
  rw [abs_of_nonneg (rW_nonneg n)]; exact rW_le n

lemma div_sqrt_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a / Real.sqrt n ≤ a * Real.exp (-(1 / 2) * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ha
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn', div_eq_mul_inv, ← Real.exp_neg]
    apply le_of_eq; congr 2; ring

open FleetPrimeOnlyRH in
lemma norm_tw_term_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (b α : ℝ) (n : ℕ) :
    ‖((a n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n))‖
      ≤ |a n| * vW b n := by
  have h0 : 0 ≤ a n / Real.sqrt n := div_nonneg (ha n) (Real.sqrt_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (ha n)]
  have h1 : ‖c n * gauss b α (Real.log n)‖ ≤ Real.exp (-b * Real.log n ^ 2) := by
    rw [norm_mul, norm_gauss]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hc n)
  have h2 : ‖(starRingEnd ℂ) (c n) * gauss b α (-Real.log n)‖
      ≤ Real.exp (-b * Real.log n ^ 2) := by
    rw [norm_mul, RCLike.norm_conj, norm_gauss, neg_sq]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hc n)
  have h3 := (norm_add_le (c n * gauss b α (Real.log n))
    ((starRingEnd ℂ) (c n) * gauss b α (-Real.log n))).trans (add_le_add h1 h2)
  unfold vW
  calc a n / Real.sqrt n
        * ‖c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n)‖
      ≤ a n * Real.exp (-(1 / 2) * Real.log n)
        * (Real.exp (-b * Real.log n ^ 2) + Real.exp (-b * Real.log n ^ 2)) :=
        mul_le_mul (div_sqrt_le (ha n) n) h3 (norm_nonneg _)
          (mul_nonneg (ha n) (Real.exp_pos _).le)
    _ = a n * (Real.exp (-(1 / 2) * Real.log n) * (2 * Real.exp (-b * Real.log n ^ 2))) := by
        ring

open FleetPrimeOnlyRH in
lemma summable_tw_term {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (haΛ : ∀ n, |a n| ≤ Λ n) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun n : ℕ => ((a n / Real.sqrt n : ℝ) : ℂ)
      * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n))) :=
  Summable.of_norm_bounded (summable_c_vW haΛ hb) (norm_tw_term_le ha hc b α)

open FleetPrimeOnlyRH in
/-- **Dropping the proper prime powers costs `O(b^{-1/2})`**, uniformly in `α` and in the
coefficients `c` of modulus `≤ 1`. -/
theorem norm_twSum_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) →
    ∀ α b : ℝ, 0 < b → b ≤ 1 →
      ‖twSum (fun n => Λ n) c (gauss b α) - twSum thetaW c (gauss b α)‖
        ≤ Real.sqrt (π / b) * K := by
  obtain ⟨K, hK, hR⟩ := tsum_rW_le
  refine ⟨K, hK, fun c hc α b hb hb1 => ?_⟩
  have hsΛ := summable_tw_term (a := fun n => Λ n)
    (fun n => ArithmeticFunction.vonMangoldt_nonneg) abs_vonMangoldt_le hc hb α
  have hsθ := summable_tw_term thetaW_nonneg abs_thetaW_le hc hb α
  have hsr := summable_tw_term rW_nonneg abs_rW_le hc hb α
  have e : twSum (fun n => Λ n) c (gauss b α) - twSum thetaW c (gauss b α)
      = ∑' n : ℕ, ((rW n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n)) := by
    unfold twSum
    rw [← hsΛ.tsum_sub hsθ]
    refine tsum_congr (fun n => ?_)
    unfold rW; push_cast; ring
  rw [e]
  have hnorm := hsr.norm
  calc ‖∑' n : ℕ, ((rW n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n))‖
      ≤ ∑' n : ℕ, ‖((rW n / Real.sqrt n : ℝ) : ℂ)
        * (c n * gauss b α (Real.log n) + (starRingEnd ℂ) (c n) * gauss b α (-Real.log n))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, rW n * vW b n := by
        refine Summable.tsum_le_tsum (fun n => ?_) hnorm ?_
        · have := norm_tw_term_le rW_nonneg hc b α n
          rwa [abs_of_nonneg (rW_nonneg n)] at this
        · simpa [abs_of_nonneg (rW_nonneg _)] using summable_c_vW abs_rW_le hb
    _ ≤ _ := hR b hb hb1

/-! ## The total mass of the Gaussian transform -/

/-- `∫ gaussHat b α r dr = 2π` (Fourier inversion at `0` for the Gaussian). -/
theorem integral_gaussHat {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∫ r : ℝ, gaussHat b α (r : ℂ) = 2 * π := by
  have h1 : ∀ r : ℝ, gaussHat b α (r : ℂ)
      = ((Real.sqrt (π / b) * Real.exp (-(1 / (4 * b)) * (r - α) ^ 2) : ℝ) : ℂ) := by
    intro r
    rw [gaussHat_eq hb]
    push_cast
    congr 2
    ring
  simp_rw [h1]
  rw [show (∫ r : ℝ, ((Real.sqrt (π / b) * Real.exp (-(1 / (4 * b)) * (r - α) ^ 2) : ℝ) : ℂ))
      = ((∫ r : ℝ, Real.sqrt (π / b) * Real.exp (-(1 / (4 * b)) * (r - α) ^ 2) : ℝ) : ℂ)
      from integral_ofReal, integral_const_mul,
    integral_sub_right_eq_self (fun r : ℝ => Real.exp (-(1 / (4 * b)) * r ^ 2)) α,
    integral_gaussian, ← Real.sqrt_mul (by positivity),
    show π / b * (π / (1 / (4 * b))) = (2 * π) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]
  push_cast; ring

end LGauss

end
