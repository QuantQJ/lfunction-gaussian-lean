import LGauss.Dirichlet
import Zeta23.WeilEF.Main
import Zeta23.RvM.LocalCount
import Zeta23.Statement.SeamClosed

/-!
# Two zero configurations together, and the zeta side

* `family_iff_nonneg`, `family_twoPoint`, `family_of_twoPoint`, `family_iff_norm_le` : the
  criteria of `AbstractGaussianCriterion` for a `StripFamily` whose trace is a given function
  `A b α`.
* `ordPair Z₁ Z₂` : the ordinates of two zero configurations, listed together with multiplicity
  (disjoint union of the index types); `stripFamily_pair`, `tsum_pair`, `onLine_pair_iff`.
* `zeta_gaussian_explicit_formula` : the Gaussian explicit formula for the Riemann zeta function,
  from `Zeta23.WeilEF.EF_lit_zetaZeroConfig`:
  `∑_ρ m_ρ gaussHat b α (γ_ρ) = gaussHat b α (i/2) + gaussHat b α (−i/2) + archTerm 0 b α − log π
  − ∑ₙ Λ(n) n^{-1/2} (g(log n) + g(−log n))`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace LGauss

open GaussianTest Zeta23

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## Criteria for a family with a given trace -/

lemma Rb_eq_re {ι : Type*} {t : ι → ℂ} {A : ℝ → ℝ → ℂ}
    (hA : ∀ b : ℝ, 0 < b → ∀ α : ℝ, ∑' x : ι, gaussHat b α (t x) = A b α) {b : ℝ} (hb : 0 < b)
    (α : ℝ) : AbstractGaussianCriterion.Rb t b α = (A b α).re := by
  unfold AbstractGaussianCriterion.Rb
  rw [hA b hb α]

section family

variable {ι : Type*} {t : ι → ℂ} (hF : AbstractGaussianCriterion.StripFamily t)
  {A : ℝ → ℝ → ℂ} (hA : ∀ b : ℝ, 0 < b → ∀ α : ℝ, ∑' x : ι, gaussHat b α (t x) = A b α)

include hF hA

theorem family_iff_nonneg :
    (∀ x : ι, (t x).im = 0) ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (A b α).re := by
  rw [AbstractGaussianCriterion.im_eq_zero_iff_Rb_nonneg hF]
  refine forall_congr' (fun b => forall_congr' (fun hb => forall_congr' (fun _ =>
    forall_congr' (fun α => ?_))))
  rw [Rb_eq_re hA hb α]

theorem family_twoPoint (h : ∀ x : ι, (t x).im = 0) {b : ℝ} (hb : 0 < b) (α s : ℝ) :
    (A b (α + s)).re ^ 2 ≤ Real.exp (s ^ 2 / (2 * b)) * (A b α).re * (A b (α + 2 * s)).re := by
  rw [← Rb_eq_re hA hb, ← Rb_eq_re hA hb, ← Rb_eq_re hA hb]
  exact AbstractGaussianCriterion.twoPoint_of_im_eq_zero hF h hb α s

theorem family_of_twoPoint
    (hlc : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α s : ℝ,
      (A b (α + s)).re ^ 2 ≤ Real.exp (s ^ 2 / (2 * b)) * (A b α).re * (A b (α + 2 * s)).re)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (A b α₀).re) :
    ∀ x : ι, (t x).im = 0 := by
  refine AbstractGaussianCriterion.im_eq_zero_of_twoPoint hF ?_ ?_
  · intro b hb hb1 α s
    rw [Rb_eq_re hA hb, Rb_eq_re hA hb, Rb_eq_re hA hb]
    exact hlc b hb hb1 α s
  · intro b hb hb1
    obtain ⟨α₀, hα₀⟩ := hseed b hb hb1
    exact ⟨α₀, by rw [Rb_eq_re hA hb]; exact hα₀⟩

theorem family_iff_norm_le :
    (∀ x : ι, (t x).im = 0) ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖A b α‖ ≤ Real.sqrt (π / b) * C := by
  rw [AbstractGaussianCriterion.im_eq_zero_iff_trace_bound hF]
  refine forall_congr' (fun α => exists_congr (fun C => forall_congr' (fun b =>
    forall_congr' (fun hb => forall_congr' (fun _ => ?_)))))
  rw [hA b hb α]

end family

/-! ## Two zero configurations -/

/-- The ordinates of two zero configurations, listed together with multiplicity. -/
def ordPair (Z₁ Z₂ : ZeroConfig) : Idx Z₁ ⊕ Idx Z₂ → ℂ := Sum.elim (ord Z₁) (ord Z₂)

section pair

variable (Z₁ Z₂ : ZeroConfig)
  (hopen₁ : ∀ ρ ∈ Z₁.carrier, 0 < ρ.re ∧ ρ.re < 1)
  (hZ₁ : Summable (fun ρ : Z₁.carrier => (Z₁.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))
  (hopen₂ : ∀ ρ ∈ Z₂.carrier, 0 < ρ.re ∧ ρ.re < 1)
  (hZ₂ : Summable (fun ρ : Z₂.carrier => (Z₂.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))))

include hopen₁ hZ₁ hopen₂ hZ₂ in
theorem stripFamily_pair : AbstractGaussianCriterion.StripFamily (ordPair Z₁ Z₂) := by
  have h₁ := stripFamily Z₁ hopen₁ hZ₁
  have h₂ := stripFamily Z₂ hopen₂ hZ₂
  refine ⟨fun x => ?_, Summable.sum _ h₁.summable_re h₂.summable_re⟩
  cases x with
  | inl x => exact h₁.abs_im_lt x
  | inr x => exact h₂.abs_im_lt x

include hopen₁ hZ₁ hopen₂ hZ₂ in
theorem tsum_pair {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ∀ b : ℝ, 0 < b → ∀ α : ℝ,
      ∑' ρ : Z₁.carrier, (Z₁.mult ρ : ℂ) * gaussHat b α (gammaOf ρ) = A₁ b α)
    (hA₂ : ∀ b : ℝ, 0 < b → ∀ α : ℝ,
      ∑' ρ : Z₂.carrier, (Z₂.mult ρ : ℂ) * gaussHat b α (gammaOf ρ) = A₂ b α)
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' x : Idx Z₁ ⊕ Idx Z₂, gaussHat b α (ordPair Z₁ Z₂ x) = A₁ b α + A₂ b α := by
  have h₁ := AbstractGaussianCriterion.summable_gaussHat (stripFamily Z₁ hopen₁ hZ₁) hb α
  have h₂ := AbstractGaussianCriterion.summable_gaussHat (stripFamily Z₂ hopen₂ hZ₂) hb α
  rw [Summable.tsum_sum (f := fun x => gaussHat b α (ordPair Z₁ Z₂ x)) h₁ h₂]
  show (∑' i : Idx Z₁, gaussHat b α (ord Z₁ i)) + (∑' i : Idx Z₂, gaussHat b α (ord Z₂ i)) = _
  rw [tsum_idx_gaussHat Z₁ hZ₁ hb α, hA₁ b hb α, tsum_idx_gaussHat Z₂ hZ₂ hb α, hA₂ b hb α]

theorem onLine_pair_iff :
    ((∀ ρ ∈ Z₁.carrier, ρ.re = 1 / 2) ∧ (∀ ρ ∈ Z₂.carrier, ρ.re = 1 / 2)) ↔
      ∀ x : Idx Z₁ ⊕ Idx Z₂, (ordPair Z₁ Z₂ x).im = 0 := by
  rw [onLine_iff_im_eq_zero, onLine_iff_im_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩ (x | x)
    · exact h1 x
    · exact h2 x
  · intro h
    exact ⟨fun x => h (Sum.inl x), fun x => h (Sum.inr x)⟩

end pair

/-! ## The zeta side -/

lemma gammaBracket_eq : EF.gammaBracket = wChi 0 1 := by
  funext r
  simp [EF.gammaBracket, wChi, digammaWeight, Real.log_inv, sub_eq_add_neg]

/-- The pole term `gaussHat b α (i/2) + gaussHat b α (−i/2)`. -/
def poleTerm (b α : ℝ) : ℂ := gaussHat b α (I / 2) + gaussHat b α (-I / 2)

/-- The sum over prime powers `∑ₙ Λ(n) n^{-1/2} (g(log n) + g(−log n))`, `g = gauss b α`. -/
def zetaPrimePowerSum (b α : ℝ) : ℂ := twSum (fun n => Λ n) (fun _ => 1) (gauss b α)

/-- The sum over primes `∑_p log p · p^{-1/2} (g(log p) + g(−log p))`, `g = gauss b α`. -/
def zetaPrimeSum (b α : ℝ) : ℂ := twSum FleetPrimeOnlyRH.thetaW (fun _ => 1) (gauss b α)

/-- The arithmetic side for the Riemann zeta function. -/
def zetaArithSide (b α : ℝ) : ℂ :=
  poleTerm b α + archTerm 0 b α - ((Real.log π : ℝ) : ℂ) - zetaPrimePowerSum b α

lemma zetaPrimePowerSum_eq (b α : ℝ) :
    zetaPrimePowerSum b α = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
      * (gauss b α (Real.log n) + gauss b α (-Real.log n)) := by
  unfold zetaPrimePowerSum twSum
  exact tsum_congr (fun n => by rw [map_one, one_mul, one_mul])

theorem summable_zetaZeros :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      (zetaZeroConfig.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
  obtain ⟨A₀, hA₀, h⟩ := RvM.zetaZeroConfig_local_count
  exact WeilEF.zero_sum_inv_sq_gen zetaZeroConfig hA₀ h

lemma zetaZeros_open : ∀ ρ ∈ zetaZeroConfig.carrier, 0 < ρ.re ∧ ρ.re < 1 :=
  fun _ h => ⟨h.2.1, h.2.2⟩

/-- **Gaussian explicit formula for the Riemann zeta function**, `b > 0`, `α` real. -/
theorem zeta_gaussian_explicit_formula {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' ρ : {ρ : ℂ | IsNontrivialZero ρ}, (zeroMult ρ : ℂ) * gaussHat b α (gammaOf ρ)
      = zetaArithSide b α := by
  obtain ⟨K, hK, hwb⟩ := wChi_bound (κ := 0) (q := 1) zero_le_one le_rfl
  have h := gaussian_formula zetaZeroConfig summable_zetaZeros (c := fun _ => 1)
    (fun _ => by simp) (continuous_wChi 0 1) hK hwb 1 (fun k hk hkc => ?_) hb α
  · rw [rhsOf_wChi zero_le_one 1 1 (fun _ => 1) hb α] at h
    have hlog : ((Real.log (((1 : ℕ) : ℝ) / π) : ℝ) : ℂ) = -((Real.log π : ℝ) : ℂ) := by
      rw [Nat.cast_one, one_div, Real.log_inv, Complex.ofReal_neg]
    rw [hlog] at h
    refine h.trans ?_
    unfold zetaArithSide poleTerm zetaPrimePowerSum
    ring
  · rw [(WeilEF.EF_lit_zetaZeroConfig k hk hkc).2, ← gammaBracket_eq]
    have e : twSum (fun n => Λ n) (fun _ => 1) k
        = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) := by
      unfold twSum
      exact tsum_congr (fun n => by rw [map_one, one_mul, one_mul])
    unfold EF.literatureRHS rhsOf
    rw [e, one_mul]

end LGauss

end
