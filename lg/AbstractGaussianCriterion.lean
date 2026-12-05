import GaussianTest
import RealSideBound
import ExpSumLowerBound
import Mathlib

/-!
# Gaussian criterion for a family of points in a horizontal strip

`t : ι → ℂ` is a family of complex numbers (multiplicity is carried by the index type `ι`).
`StripFamily t` collects the two hypotheses used throughout:

* `abs_im_lt`   : `|Im (t x)| < 1/2` for every `x`;
* `summable_re` : `∑ₓ 1 / (1 + (Re (t x))²) < ∞`.

The window is `GaussianTest.gaussHat b α z = √(π/b) · exp (−(z − α)² / (4b))`
(`GaussianTest.gaussHat_eq`), and the trace is `∑' x, gaussHat b α (t x)`; its real part is
`Rb t b α`.

Main statements (all for an arbitrary index type and an arbitrary `StripFamily`):

* `im_eq_zero_iff_heat_positivity` : every `t x` is real ⇔ `0 ≤ Re ∑' x, gaussHat b α (t x)` for all
  `0 < b ≤ 1` and all real `α`.
* `im_eq_zero_iff_trace_bound` : every `t x` is real ⇔ for each `α` there is `C'` with
  `‖∑' x, gaussHat b α (t x)‖ ≤ √(π/b) · C'` for all `0 < b ≤ 1`.
* `twoPoint_of_im_eq_zero`, `im_eq_zero_of_twoPoint`, `im_eq_zero_iff_twoPoint` : the two-point
  inequality `Rb(α+h)² ≤ e^{h²/(2b)} · Rb(α) · Rb(α+2h)`.
* `summable_gaussHat` : the trace is absolutely summable for every `b > 0`.
* `Z_finite` : finitely many points with `|Re (t x) − α| < 1` (a consequence of `summable_re`).

The last section adds closure under complex conjugation (`ConjSymmetric t`: a permutation `σ` of the
index with `t (σ x) = conj (t x)`). Then the trace is real (`trace_im_eq_zero`,
`trace_eq_ofReal_Rb`), and the criteria are restated for the real number `Rb t b α`
(`im_eq_zero_iff_Rb_nonneg`, `im_eq_zero_iff_abs_Rb_le`).

The proofs follow `OffLineDetection`, `FleetTraceBoundRH`, `FleetHeatPositivityRH`,
`FleetSquareBank` and `FleetTwoPointConvexity`, with the index type of the zeta zeros replaced by
`ι` and the three zeta inputs replaced by the fields of `StripFamily`.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set Finset
open scoped Real

namespace AbstractGaussianCriterion

open GaussianTest

variable {ι : Type*} {t : ι → ℂ}

/-! ## Hypotheses -/

/-- A family of points in the open strip `|Im z| < 1/2` whose real parts are tempered:
`∑ₓ 1 / (1 + (Re (t x))²) < ∞`. -/
structure StripFamily (t : ι → ℂ) : Prop where
  abs_im_lt : ∀ x : ι, |(t x).im| < 1 / 2
  summable_re : Summable (fun x : ι => 1 / (1 + (t x).re ^ 2))

/-- `(Im (t x))² < 1/4`. -/
lemma StripFamily.im_sq_lt (hF : StripFamily t) (x : ι) : (t x).im ^ 2 < 1 / 4 := by
  have h := hF.abs_im_lt x
  have h0 := abs_nonneg (t x).im
  rw [← _root_.sq_abs]
  nlinarith

/-! ## (a) The near set -/

/-- The near set `Z t α = {x | |Re (t x) − α| < 1}`. -/
def Z (t : ι → ℂ) (α : ℝ) : Set ι := {x | |(t x).re - α| < 1}

/-- The near set is finite. -/
lemma Z_finite (hF : StripFamily t) (α : ℝ) : (Z t α).Finite := by
  refine (RealSideBound.finite_small (γ := fun x : ι => (t x).re) hF.summable_re (|α| + 1)).subset ?_
  intro x hx
  simp only [Z, Set.mem_ofPred_eq] at hx ⊢
  have := abs_sub_abs_le_abs_sub (t x).re α
  linarith

/-- The near set as a `Finset`. -/
def Zfin (hF : StripFamily t) (α : ℝ) : Finset ι := (Z_finite hF α).toFinset

lemma mem_Zfin (hF : StripFamily t) {α : ℝ} {x : ι} : x ∈ Zfin hF α ↔ |(t x).re - α| < 1 := by
  simp [Zfin, Z, Set.Finite.mem_toFinset]

/-! ## (b) Polar form of the Gaussian window -/

/-- The real exponent `v = (Im z)² − (Re z − α)²`. -/
def vE (α : ℝ) (z : ℂ) : ℝ := z.im ^ 2 - (z.re - α) ^ 2

/-- The real phase frequency `θ = −2 (Re z − α) Im z`. -/
def thetaE (α : ℝ) (z : ℂ) : ℝ := -2 * (z.re - α) * z.im

/-- `−(z − α)² = v + i θ`. -/
lemma neg_sq_eq (α : ℝ) (z : ℂ) :
    -(z - (α : ℂ)) ^ 2 = ((vE α z : ℝ) : ℂ) + I * ((thetaE α z : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [vE, thetaE, sq, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im]
    ring
  · simp only [vE, thetaE, sq, Complex.neg_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
    ring

/-- Polar form. For `s = 1/(4b)`:
`gaussHat b α z = √(π/b) · exp (v s) · exp (i θ s)` with `v = vE α z`, `θ = thetaE α z`. -/
theorem gaussHat_polar {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) {s : ℝ} (hs : s = 1 / (4 * b)) :
    gaussHat b α z = (Real.sqrt (π / b) : ℂ) * ((Real.exp (vE α z * s) : ℝ) : ℂ)
      * Complex.exp (I * ((thetaE α z : ℝ) : ℂ) * (s : ℂ)) := by
  rw [gaussHat_eq hb, mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hsC : (s : ℂ) = 1 / (4 * (b : ℂ)) := by rw [hs]; push_cast; ring
  rw [div_eq_mul_one_div, ← hsC, neg_sq_eq]
  push_cast
  ring

/-- Modulus in terms of `s = 1/(4b)`: `‖gaussHat b α z‖ = √(π/b) · exp (v s)`. -/
theorem norm_gaussHat_s {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) {s : ℝ} (hs : s = 1 / (4 * b)) :
    ‖gaussHat b α z‖ = Real.sqrt (π / b) * Real.exp (vE α z * s) := by
  rw [norm_gaussHat hb, hs]
  unfold vE
  congr 2
  exact div_eq_mul_one_div _ _

/-- Real part in polar form: `Re gaussHat b α z = √(π/b) · exp (v s) · cos (θ s)`. -/
lemma re_gaussHat_polar {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) {s : ℝ} (hs : s = 1 / (4 * b)) :
    (gaussHat b α z).re
      = Real.sqrt (π / b) * Real.exp (vE α z * s) * Real.cos (thetaE α z * s) := by
  rw [gaussHat_polar hb α z hs]
  have e : I * ((thetaE α z : ℝ) : ℂ) * (s : ℂ) = ((thetaE α z * s : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, show (Real.sqrt (π / b) : ℂ) * ((Real.exp (vE α z * s) : ℝ) : ℂ)
      = ((Real.sqrt (π / b) * Real.exp (vE α z * s) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-! ## (c) Summability of the trace and the tail bound over the far points -/

/-- The trace `∑' x, gaussHat b α (t x)` is absolutely summable for every width `b > 0`. -/
theorem summable_gaussHat (hF : StripFamily t) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun x : ι => gaussHat b α (t x)) := by
  have hs : Summable (fun x : ι => Real.exp (1 / (16 * b)) * RealSideBound.term b α (t x).re) :=
    (RealSideBound.summable_term (γ := fun x : ι => (t x).re) hF.summable_re b hb α).mul_left _
  refine Summable.of_norm_bounded hs (fun x => ?_)
  rw [norm_gaussHat hb]
  unfold RealSideBound.term
  have hexp : ((t x).im ^ 2 - ((t x).re - α) ^ 2) / (4 * b)
      ≤ 1 / (16 * b) + -((t x).re - α) ^ 2 / (4 * b) := by
    have e : 1 / (16 * b) + -((t x).re - α) ^ 2 / (4 * b)
        = (1 / 4 - ((t x).re - α) ^ 2) / (4 * b) := by
      field_simp
      ring
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    linarith [hF.im_sq_lt x]
  calc Real.sqrt (π / b) * Real.exp (((t x).im ^ 2 - ((t x).re - α) ^ 2) / (4 * b))
      ≤ Real.sqrt (π / b) * Real.exp (1 / (16 * b) + -((t x).re - α) ^ 2 / (4 * b)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (Real.sqrt_nonneg _)
    _ = Real.exp (1 / (16 * b))
          * (Real.sqrt (π / b) * Real.exp (-((t x).re - α) ^ 2 / (4 * b))) := by
        rw [Real.exp_add]; ring

/-- The far-point weight `w t α x = exp (−(Re (t x) − α)² / 4)`. -/
def w (t : ι → ℂ) (α : ℝ) (x : ι) : ℝ := Real.exp (-((t x).re - α) ^ 2 / 4)

lemma w_nonneg (α : ℝ) (x : ι) : 0 ≤ w t α x := by unfold w; positivity

/-- The far-point weights are summable. -/
theorem summable_w (hF : StripFamily t) (α : ℝ) : Summable (w t α) := by
  obtain ⟨C, hC⟩ := RealSideBound.gaussian_le_inv_sq α
  refine Summable.of_nonneg_of_le (w_nonneg α) (fun x => ?_) (hF.summable_re.mul_left C)
  unfold w
  calc Real.exp (-((t x).re - α) ^ 2 / 4) ≤ C / (1 + (t x).re ^ 2) := hC _
    _ = C * (1 / (1 + (t x).re ^ 2)) := by ring

/-- Exponent inequality for the far points: if `(Im z)² < 1/4`, `|Re z − α| ≥ 1` and `0 < b ≤ 1`,
then `((Im z)² − (Re z − α)²)/(4b) ≤ −3/(16b) + 1/4 − (Re z − α)²/4`. -/
lemma far_exponent_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {α : ℝ} {z : ℂ}
    (him : z.im ^ 2 < 1 / 4) (hre : 1 ≤ |z.re - α|) :
    (z.im ^ 2 - (z.re - α) ^ 2) / (4 * b) ≤ -3 / (16 * b) + 1 / 4 - (z.re - α) ^ 2 / 4 := by
  have hX : 1 ≤ (z.re - α) ^ 2 := by
    rw [← _root_.sq_abs]
    nlinarith [abs_nonneg (z.re - α)]
  have heq : -3 / (16 * b) + 1 / 4 - (z.re - α) ^ 2 / 4
      = (-3 / 4 + b - b * (z.re - α) ^ 2) / (4 * b) := by
    field_simp
    ring
  rw [heq, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hb1)]

/-- Pointwise far bound: for `x ∉ Z t α` and `0 < b ≤ 1`,
`‖gaussHat b α (t x)‖ ≤ √(π/b) · exp (−3/(16b)) · (e^{1/4} · w t α x)`. -/
lemma norm_gaussHat_far (hF : StripFamily t) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {α : ℝ} {x : ι}
    (hx : x ∉ Z t α) :
    ‖gaussHat b α (t x)‖
      ≤ Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * (Real.exp (1 / 4) * w t α x) := by
  have hre : 1 ≤ |(t x).re - α| := by
    simp only [Z, Set.mem_ofPred_eq, not_lt] at hx
    exact hx
  rw [norm_gaussHat hb]
  have h := far_exponent_le hb hb1 (hF.im_sq_lt x) hre
  calc Real.sqrt (π / b) * Real.exp (((t x).im ^ 2 - ((t x).re - α) ^ 2) / (4 * b))
      ≤ Real.sqrt (π / b) * Real.exp (-3 / (16 * b) + 1 / 4 - ((t x).re - α) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (Real.sqrt_nonneg _)
    _ = Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * (Real.exp (1 / 4) * w t α x) := by
        unfold w
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_div]
        ring_nf

/-- Tail bound. There is `C ≥ 0` with
`‖∑'ₓ (Z t α)ᶜ.indicator (gaussHat b α ∘ t) x‖ ≤ √(π/b) · exp (−3/(16b)) · C` for all
`0 < b ≤ 1`. -/
theorem tail_bound (hF : StripFamily t) (α : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ‖∑' x : ι, (Z t α)ᶜ.indicator (fun x => gaussHat b α (t x)) x‖
      ≤ Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * C := by
  refine ⟨Real.exp (1 / 4) * ∑' x, w t α x,
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg (w_nonneg α)), fun b hb hb1 => ?_⟩
  have hg : HasSum
      (fun x => Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * (Real.exp (1 / 4) * w t α x))
      (Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * (Real.exp (1 / 4) * ∑' x, w t α x)) := by
    have hsw : Summable (fun x => Real.exp (1 / 4) * w t α x) := (summable_w hF α).mul_left _
    have := (hsw.mul_left (Real.sqrt (π / b) * Real.exp (-3 / (16 * b)))).hasSum
    rw [tsum_mul_left, tsum_mul_left] at this
    exact this
  refine tsum_of_norm_bounded hg (fun x => ?_)
  by_cases hx : x ∈ (Z t α)ᶜ
  · rw [Set.indicator_of_mem hx]
    exact norm_gaussHat_far hF hb hb1 hx
  · rw [Set.indicator_of_notMem hx, norm_zero]
    have := w_nonneg (t := t) α x
    positivity

/-! ## (d) Real points -/

/-- If `Im z = 0` then `z` is the coercion of its real part. -/
lemma eq_ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = ((z.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hz

/-- If every `t x` is real, the trace is the (coerced) real sum of positive Gaussians
`∑' x, √(π/b) · exp (−(Re (t x) − α)² / (4b))`. -/
lemma trace_eq_ofReal_of_im_eq_zero (hreal : ∀ x : ι, (t x).im = 0) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' x : ι, gaussHat b α (t x) = ((∑' x : ι, RealSideBound.term b α (t x).re : ℝ) : ℂ) := by
  have he : (fun x : ι => gaussHat b α (t x))
      = fun x => ((RealSideBound.term b α (t x).re : ℝ) : ℂ) := by
    funext x
    conv_lhs => rw [eq_ofReal_re_of_im_eq_zero (hreal x)]
    rw [gaussHat_real hb]
    rfl
  rw [he, ← Complex.ofReal_tsum]

/-- A finite family of reals bounded by `M` has a gap below `M`: some `ε > 0` with
`v x ≤ M − ε` whenever `v x ≠ M`. -/
lemma exists_gap (Zf : Finset ι) (v : ι → ℝ) (M : ℝ) (hM : ∀ x ∈ Zf, v x ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Zf, v x ≠ M → v x ≤ M - ε := by
  classical
  set R := Zf.filter (fun x => v x ≠ M) with hR
  by_cases hne : R.Nonempty
  · obtain ⟨xr, hxr, hmax⟩ := Finset.exists_max_image R v hne
    have hxr' := Finset.mem_filter.mp hxr
    have hlt : v xr < M := lt_of_le_of_ne (hM xr hxr'.1) hxr'.2
    refine ⟨M - v xr, by linarith, fun x hx hvx => ?_⟩
    have := hmax x (Finset.mem_filter.mpr ⟨hx, hvx⟩)
    linarith
  · refine ⟨1, one_pos, fun x hx hvx => ?_⟩
    exact absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hvx⟩⟩ hne

/-- Splitting the trace at the near set: `∑' f = ∑_{Zfin α} f + ∑' (Z t α)ᶜ.indicator f`. -/
lemma tsum_split (hF : StripFamily t) (α : ℝ) (f : ι → ℂ) (hf : Summable f) :
    ∑' x, f x = ∑ x ∈ Zfin hF α, f x + ∑' x, (Z t α)ᶜ.indicator f x := by
  have h1 : Summable ((Z t α).indicator f) := hf.indicator _
  have h2 : Summable ((Z t α)ᶜ.indicator f) := hf.indicator _
  have hfin : ∑' x, (Z t α).indicator f x = ∑ x ∈ Zfin hF α, f x := by
    rw [tsum_eq_sum (s := Zfin hF α)]
    · refine Finset.sum_congr rfl (fun x hx => ?_)
      exact Set.indicator_of_mem ((Set.Finite.mem_toFinset _).1 hx) f
    · intro x hx
      exact Set.indicator_of_notMem (fun h => hx ((Set.Finite.mem_toFinset _).2 h)) f
  calc ∑' x, f x = ∑' x, ((Z t α).indicator f x + (Z t α)ᶜ.indicator f x) := by
        simp only [Set.indicator_self_add_compl_apply]
    _ = ∑' x, (Z t α).indicator f x + ∑' x, (Z t α)ᶜ.indicator f x := h1.tsum_add h2
    _ = ∑ x ∈ Zfin hF α, f x + ∑' x, (Z t α)ᶜ.indicator f x := by rw [hfin]

/-- The bound function `C' e^{−Ms} + N e^{−εs} + C e^{−(M + 3/4)s}` tends to `0` when
`M, ε > 0`. -/
lemma tendsto_bound (C' N C M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    Tendsto (fun s : ℝ => C' * Real.exp (-(M * s)) + N * Real.exp (-(ε * s))
      + C * Real.exp (-((M + 3 / 4) * s))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-(M * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hM)
  have h2 : Tendsto (fun s : ℝ => Real.exp (-(ε * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
  have h3 : Tendsto (fun s : ℝ => Real.exp (-((M + 3 / 4) * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith))
  have := ((h1.const_mul C').add (h2.const_mul N)).add (h3.const_mul C)
  simpa using this

/-! ## (e) The `O(b^{-1/2})` criterion -/

/-- Quantitative estimate. Fix `α`, a finite set `S ⊆ Zfin α` on which `vE α (t x) = M`, with
`vE α (t x) ≤ M − ε` on `Zfin α \ S`, and a bound `‖trace‖ ≤ √(π/b) · C'` for `0 < b ≤ 1`.
Then for every `s ≥ 1/4` the unimodular sum `E s = ∑_{x ∈ S} exp (i θₓ s)` satisfies
`exp (M s) ‖E s‖ ≤ C' + |Zfin α| exp ((M − ε) s) + C exp (−3s/4)`. -/
theorem key_estimate_of_bound (hF : StripFamily t)
    (α : ℝ) (S : Finset ι) (hSsub : S ⊆ Zfin hF α) (M ε C C' : ℝ)
    (hSM : ∀ x ∈ S, vE α (t x) = M)
    (hgap : ∀ x ∈ Zfin hF α, x ∉ S → vE α (t x) ≤ M - ε)
    (hC : ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, (Z t α)ᶜ.indicator (fun x => gaussHat b α (t x)) x‖
        ≤ Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * C)
    (hZ : ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, gaussHat b α (t x)‖ ≤ Real.sqrt (π / b) * C')
    (s : ℝ) (hs : 1 / 4 ≤ s) :
    Real.exp (M * s) * ‖∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ))‖
      ≤ C' + (Zfin hF α).card * Real.exp ((M - ε) * s) + C * Real.exp (-(3 / 4) * s) := by
  classical
  set b : ℝ := 1 / (4 * s) with hb_def
  have hs0 : 0 < s := by linarith
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [hb_def, div_le_one (by positivity)]
    linarith
  have hsb : s = 1 / (4 * b) := by
    rw [hb_def]
    field_simp
  have h316 : -3 / (16 * b) = -(3 / 4) * s := by
    rw [hb_def]
    field_simp
    ring
  have hsqrt : 0 < Real.sqrt (π / b) := Real.sqrt_pos.2 (div_pos Real.pi_pos hb)
  set f : ι → ℂ := fun x => gaussHat b α (t x) with hf_def
  have hfS : Summable f := summable_gaussHat hF hb α
  -- the trace, split three ways
  have hsplit := tsum_split hF α f hfS
  rw [← Finset.sum_filter_add_sum_filter_not (Zfin hF α) (fun x => x ∈ S)] at hsplit
  have hfilt : (Zfin hF α).filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  rw [hfilt] at hsplit
  -- the `S`-part is `√(π/b) exp(M s) · E s`
  have hSpart : ∑ x ∈ S, f x
      = ((Real.sqrt (π / b) * Real.exp (M * s) : ℝ) : ℂ)
        * ∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [hf_def]
    rw [gaussHat_polar hb α (t x) hsb, hSM x hx]
    push_cast
    ring
  -- the middle part
  have hmid : ‖∑ x ∈ (Zfin hF α).filter (fun x => x ∉ S), f x‖
      ≤ (Zfin hF α).card * (Real.sqrt (π / b) * Real.exp ((M - ε) * s)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.sqrt (π / b) * Real.exp ((M - ε) * s))
      (fun x hx => ?_)).trans ?_
    · have hx' := Finset.mem_filter.mp hx
      simp only [hf_def]
      rw [norm_gaussHat_s hb α (t x) hsb]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (hgap x hx'.1 hx'.2) hs0.le
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_filter_le _ _
  -- the tail and the trace bound
  have htail := hC b hb hb1
  have hreal := hZ b hb hb1
  change ‖∑' x, f x‖ ≤ Real.sqrt (π / b) * C' at hreal
  -- assemble: `‖S-part‖ ≤ ‖total‖ + ‖mid‖ + ‖tail‖`
  have hkey : ‖∑ x ∈ S, f x‖ ≤ Real.sqrt (π / b) * C'
      + (Zfin hF α).card * (Real.sqrt (π / b) * Real.exp ((M - ε) * s))
      + Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * C := by
    have : ∑ x ∈ S, f x = ∑' x, f x - ∑ x ∈ (Zfin hF α).filter (fun x => x ∉ S), f x
        - ∑' x, (Z t α)ᶜ.indicator f x := by
      rw [hsplit]; ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add hreal hmid)) htail
  rw [hSpart, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    _root_.abs_of_nonneg (by positivity), h316] at hkey
  -- divide by `√(π/b)`
  have hkey' : Real.sqrt (π / b) * (Real.exp (M * s)
      * ‖∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ))‖)
      ≤ Real.sqrt (π / b) * (C' + (Zfin hF α).card * Real.exp ((M - ε) * s)
        + C * Real.exp (-(3 / 4) * s)) := by
    convert hkey using 1 <;> ring
  exact le_of_mul_le_mul_left hkey' hsqrt

/-- If for every centre `α` the trace is bounded by `√(π/b) · C'` for `0 < b ≤ 1`, then every
`t x` is real. -/
theorem im_eq_zero_of_trace_bound (hF : StripFamily t)
    (hZ : ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, gaussHat b α (t x)‖ ≤ Real.sqrt (π / b) * C') :
    ∀ x : ι, (t x).im = 0 := by
  classical
  intro x₀
  by_contra hβ
  set α : ℝ := (t x₀).re with hα
  -- `x₀` lies in the near set
  have hx₀ : x₀ ∈ Zfin hF α := by
    rw [mem_Zfin, hα, sub_self, abs_zero]
    exact one_pos
  have hne : (Zfin hF α).Nonempty := ⟨x₀, hx₀⟩
  -- the maximal value `M` of `v` on the near set
  obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image (Zfin hF α) (fun x => vE α (t x)) hne
  set M : ℝ := vE α (t xm) with hM_def
  have hMpos : 0 < M := by
    have h0 : vE α (t x₀) = (t x₀).im ^ 2 := by
      simp only [vE, hα, sub_self]
      ring
    have h1 : 0 < (t x₀).im ^ 2 := by positivity
    have := hmax x₀ hx₀
    linarith
  -- the set `S` where the maximum is attained, and the gap `ε`
  set S : Finset ι := (Zfin hF α).filter (fun x => vE α (t x) = M) with hS_def
  have hSsub : S ⊆ Zfin hF α := Finset.filter_subset _ _
  have hSne : S.Nonempty := ⟨xm, Finset.mem_filter.mpr ⟨hxm, rfl⟩⟩
  have hSM : ∀ x ∈ S, vE α (t x) = M := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨ε, hε, hgap⟩ :=
    exists_gap (Zfin hF α) (fun x => vE α (t x)) M (fun x hx => hmax x hx)
  have hgap' : ∀ x ∈ Zfin hF α, x ∉ S → vE α (t x) ≤ M - ε := by
    intro x hx hxS
    refine hgap x hx (fun h => hxS (Finset.mem_filter.mpr ⟨hx, h⟩))
  -- constants
  obtain ⟨C, -, hC⟩ := tail_bound hF α
  obtain ⟨C', hC'⟩ := hZ α
  -- the quantitative estimate, in the form `‖E s‖ ≤ B s`
  have hEst : ∀ s : ℝ, 1 / 4 ≤ s →
      ‖∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ))‖
        ≤ C' * Real.exp (-(M * s)) + (Zfin hF α).card * Real.exp (-(ε * s))
          + C * Real.exp (-((M + 3 / 4) * s)) := by
    intro s hs
    have h := key_estimate_of_bound hF α S hSsub M ε C C' hSM hgap' hC hC' s hs
    have hexp : 0 < Real.exp (M * s) := Real.exp_pos _
    refine le_of_mul_le_mul_right ?_ hexp
    have e1 : Real.exp (-(M * s)) * Real.exp (M * s) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(ε * s)) * Real.exp (M * s) = Real.exp ((M - ε) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-((M + 3 / 4) * s)) * Real.exp (M * s) = Real.exp (-(3 / 4) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ))‖ * Real.exp (M * s)
        = Real.exp (M * s)
            * ‖∑ x ∈ S, Complex.exp (I * ((thetaE α (t x) : ℝ) : ℂ) * (s : ℂ))‖ := by
          ring
      _ ≤ C' + (Zfin hF α).card * Real.exp ((M - ε) * s) + C * Real.exp (-(3 / 4) * s) := h
      _ = (C' * Real.exp (-(M * s)) + (Zfin hF α).card * Real.exp (-(ε * s))
          + C * Real.exp (-((M + 3 / 4) * s))) * Real.exp (M * s) := by
          linear_combination (-C') * e1 - ((Zfin hF α).card : ℝ) * e2 - C * e3
  -- the bound tends to `0`, so it is `< 1/2` for large `s`
  have hB := tendsto_bound C' (Zfin hF α).card C M ε hMpos hε
  obtain ⟨S₁, hS₁⟩ :=
    Filter.eventually_atTop.mp (hB.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  -- but `‖E s‖ ≥ 1/2` at arbitrarily large `s`
  obtain ⟨s, hs, hlarge⟩ :=
    ExpSumLowerBound.exists_large_of_nonempty S hSne (fun x => thetaE α (t x)) (max S₁ (1 / 4))
  have hs1 : S₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs2 : 1 / 4 ≤ s := le_trans (le_max_right _ _) hs
  have := hS₁ s hs1
  have := hEst s hs2
  linarith

/-- If every `t x` is real, then for every centre `α` the trace is bounded by `√(π/b) · C'` for
`0 < b ≤ 1`. -/
theorem trace_bound_of_im_eq_zero (hF : StripFamily t) (hreal : ∀ x : ι, (t x).im = 0) :
    ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, gaussHat b α (t x)‖ ≤ Real.sqrt (π / b) * C' := by
  intro α
  obtain ⟨C', hC'⟩ :=
    RealSideBound.tsum_term_le (γ := fun x : ι => (t x).re) hF.summable_re α
  refine ⟨C', fun b hb hb1 => ?_⟩
  rw [trace_eq_ofReal_of_im_eq_zero hreal hb α, Complex.norm_real, Real.norm_eq_abs,
    _root_.abs_of_nonneg (RealSideBound.tsum_term_nonneg (γ := fun x : ι => (t x).re) b α)]
  exact hC' b hb hb1

/-- **Criterion (ii).** Every `t x` is real iff, for every centre `α`, the trace is
`O(b^{-1/2})`: bounded by `√(π/b) · C'` uniformly for `0 < b ≤ 1`. -/
theorem im_eq_zero_iff_trace_bound (hF : StripFamily t) :
    (∀ x : ι, (t x).im = 0) ↔ ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, gaussHat b α (t x)‖ ≤ Real.sqrt (π / b) * C' :=
  ⟨trace_bound_of_im_eq_zero hF, im_eq_zero_of_trace_bound hF⟩

/-! ## (f) The sign criterion -/

/-- Real-part estimate: with nonnegative real part of the trace at `α` (for every `0 < b ≤ 1`), a
dominant set `S` sharing `|θ| = ω` satisfies
`−|S| cos(ω s) e^{M s} ≤ |Zfin α| e^{(M−ε)s} + C e^{−3s/4}`. -/
theorem re_key_estimate (hF : StripFamily t) {α : ℝ} {S : Finset ι} (hSsub : S ⊆ Zfin hF α)
    {M ε C ω : ℝ}
    (hSM : ∀ x ∈ S, vE α (t x) = M)
    (hSθ : ∀ x ∈ S, |thetaE α (t x)| = ω)
    (hgap : ∀ x ∈ Zfin hF α, x ∉ S → vE α (t x) ≤ M - ε)
    (hC : ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : ι, (Z t α)ᶜ.indicator (fun x => gaussHat b α (t x)) x‖
        ≤ Real.sqrt (π / b) * Real.exp (-3 / (16 * b)) * C)
    (hpos : ∀ b : ℝ, 0 < b → b ≤ 1 → 0 ≤ (∑' x : ι, gaussHat b α (t x)).re)
    (s : ℝ) (hs : 1 / 4 ≤ s) :
    -((S.card : ℝ) * Real.cos (ω * s)) * Real.exp (M * s)
      ≤ (Zfin hF α).card * Real.exp ((M - ε) * s) + C * Real.exp (-(3 / 4) * s) := by
  classical
  set b : ℝ := 1 / (4 * s) with hb_def
  have hs0 : 0 < s := by linarith
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [hb_def, div_le_one (by positivity)]
    linarith
  have hsb : s = 1 / (4 * b) := by rw [hb_def]; field_simp
  have h316 : -3 / (16 * b) = -(3 / 4) * s := by rw [hb_def]; field_simp; ring
  have hsqrt : 0 < Real.sqrt (π / b) := Real.sqrt_pos.2 (div_pos Real.pi_pos hb)
  set f : ι → ℂ := fun x => gaussHat b α (t x) with hf_def
  have hfS : Summable f := summable_gaussHat hF hb α
  have hsplit := tsum_split hF α f hfS
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Real.sqrt (π / b) * Real.exp (M * s) * Real.cos (ω * s) :=
    ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Real.sqrt (π / b) * Real.exp ((M - ε) * s) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  -- pointwise bound on the near sum
  have hpt : ∀ x ∈ Zfin hF α, (f x).re ≤ if x ∈ S then A else B := by
    intro x hx
    split_ifs with hxS
    · simp only [hf_def, hAdef]
      rw [re_gaussHat_polar hb α (t x) hsb, hSM x hxS]
      have hc : Real.cos (thetaE α (t x) * s) = Real.cos (ω * s) := by
        rw [← hSθ x hxS]
        rcases abs_choice (thetaE α (t x)) with h | h <;> rw [h]
        rw [neg_mul, Real.cos_neg]
      rw [hc]
    · have h1 := Complex.re_le_norm (f x)
      simp only [hf_def] at h1 ⊢
      rw [norm_gaussHat_s hb α (t x) hsb] at h1
      rw [hBdef]
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_right (hgap x hx hxS) hs0.le
  have hnear : (∑ x ∈ Zfin hF α, f x).re ≤ (S.card : ℝ) * A + (Zfin hF α).card * B := by
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hfilt : (Zfin hF α).filter (fun x => x ∈ S) = S := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
    rw [hfilt]
    have : (((Zfin hF α).filter (fun x => x ∉ S)).card : ℝ) ≤ (Zfin hF α).card := by
      exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  have htail := hC b hb hb1
  rw [h316] at htail
  have h2 : (∑' x, (Z t α)ᶜ.indicator f x).re ≤ ‖∑' x, (Z t α)ᶜ.indicator f x‖ := by
    exact Complex.re_le_norm (∑' x, (Z t α)ᶜ.indicator f x)
  have ht : (∑' x, (Z t α)ᶜ.indicator f x).re
      ≤ Real.sqrt (π / b) * Real.exp (-(3 / 4) * s) * C :=
    h2.trans htail
  have hp := hpos b hb hb1
  change 0 ≤ (∑' x, f x).re at hp
  rw [hsplit, Complex.add_re] at hp
  have hkey : Real.sqrt (π / b) * (-((S.card : ℝ) * Real.cos (ω * s)) * Real.exp (M * s))
      ≤ Real.sqrt (π / b)
        * ((Zfin hF α).card * Real.exp ((M - ε) * s) + C * Real.exp (-(3 / 4) * s)) := by
    have e1 : Real.sqrt (π / b) * (-((S.card : ℝ) * Real.cos (ω * s)) * Real.exp (M * s))
        = -((S.card : ℝ) * A) := by
      rw [hAdef]; ring
    have e2 : Real.sqrt (π / b)
          * ((Zfin hF α).card * Real.exp ((M - ε) * s) + C * Real.exp (-(3 / 4) * s))
        = (Zfin hF α).card * B + Real.sqrt (π / b) * Real.exp (-(3 / 4) * s) * C := by
      rw [hBdef]; ring
    rw [e1, e2]
    linarith
  exact le_of_mul_le_mul_left hkey hsqrt

set_option maxHeartbeats 4000000 in
/-- If the real part of the trace is nonnegative for every `0 < b ≤ 1` and every real `α`, then
every `t x` is real. -/
theorem im_eq_zero_of_heat_positivity (hF : StripFamily t)
    (hpos : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (∑' x : ι, gaussHat b α (t x)).re) :
    ∀ x : ι, (t x).im = 0 := by
  classical
  intro x₀
  by_contra hβ
  set α₀ : ℝ := (t x₀).re with hα₀
  have hx₀ : x₀ ∈ Zfin hF α₀ := by rw [mem_Zfin, hα₀, sub_self, abs_zero]; exact one_pos
  -- dominant set at α₀
  obtain ⟨xm, hxm, hmax⟩ :=
    Finset.exists_max_image (Zfin hF α₀) (fun x => vE α₀ (t x)) ⟨x₀, hx₀⟩
  obtain ⟨M₀, hM₀def⟩ : ∃ M₀ : ℝ, M₀ = vE α₀ (t xm) := ⟨_, rfl⟩
  rw [← hM₀def] at hmax
  have hM₀ : 0 < M₀ := by
    have h0 : vE α₀ (t x₀) = (t x₀).im ^ 2 := by simp only [vE, hα₀, sub_self]; ring
    have h1 : 0 < (t x₀).im ^ 2 := by positivity
    have := hmax x₀ hx₀; linarith
  set S₀ : Finset ι := (Zfin hF α₀).filter (fun x => vE α₀ (t x) = M₀)
  have hS₀sub : S₀ ⊆ Zfin hF α₀ := Finset.filter_subset _ _
  have hxmS₀ : xm ∈ S₀ := Finset.mem_filter.mpr ⟨hxm, hM₀def.symm⟩
  obtain ⟨ε₀, hε₀, hgap₀⟩ :=
    exists_gap (Zfin hF α₀) (fun x => vE α₀ (t x)) M₀ (fun x hx => hmax x hx)
  -- among S₀, the largest offset d = Re − α₀
  obtain ⟨xd, hxd, hdmax⟩ := Finset.exists_max_image S₀ (fun x => (t x).re - α₀) ⟨xm, hxmS₀⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = (t xd).re - α₀ := ⟨_, rfl⟩
  rw [← hddef] at hdmax
  set S₁ : Finset ι := S₀.filter (fun x => (t x).re - α₀ = d)
  have hS₁sub₀ : S₁ ⊆ S₀ := Finset.filter_subset _ _
  have hxdS₁ : xd ∈ S₁ := Finset.mem_filter.mpr ⟨hxd, hddef.symm⟩
  obtain ⟨η, hη, hgapd⟩ := exists_gap S₀ (fun x => (t x).re - α₀) d (fun x hx => hdmax x hx)
  -- offsets in S₀ are small
  have hoff : ∀ x ∈ S₀, ((t x).re - α₀) ^ 2 < 1 / 4 := by
    intro x hx
    have hv : vE α₀ (t x) = M₀ := (Finset.mem_filter.mp hx).2
    have := hF.im_sq_lt x
    simp only [vE] at hv
    linarith
  have hd2 : d ^ 2 < 1 / 4 := by rw [hddef]; exact hoff xd hxd
  have hdabs : |d| < 1 / 2 := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    exact sq_lt_sq.mp (by norm_num; linarith)
  -- the shift δ
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min (1 / 8) (min (M₀ / 4) (ε₀ / 8)) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by
    rw [hδ₀def]; exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ₀8 : δ₀ ≤ 1 / 8 := by rw [hδ₀def]; exact min_le_left _ _
  have hδ₀M : δ₀ ≤ M₀ / 4 := by rw [hδ₀def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀ε : δ₀ ≤ ε₀ / 8 := by rw [hδ₀def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδpos, hδle, hδne⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ / 2 ∧ δ ≠ d := by
    by_cases h : δ₀ / 2 = d
    · exact ⟨δ₀ / 3, by positivity, by linarith, fun h' => by rw [← h'] at h; linarith⟩
    · exact ⟨δ₀ / 2, by positivity, le_rfl, h⟩
  have hδ8 : δ ≤ 1 / 16 := by linarith
  have hδM : δ ≤ M₀ / 8 := by linarith
  have hδε : δ ≤ ε₀ / 16 := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = α₀ + δ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = M₀ + 2 * δ * d - δ ^ 2 := ⟨_, rfl⟩
  have hdl := abs_lt.mp hdabs
  have hδd : δ * -(1 / 2) ≤ δ * d := mul_le_mul_of_nonneg_left hdl.1.le hδpos.le
  have hδsq : δ ^ 2 ≤ δ / 16 := by nlinarith
  have hMpos : 0 < M := by rw [hMdef]; nlinarith
  have hvshift : ∀ x : ι, vE α (t x) = vE α₀ (t x) + 2 * δ * ((t x).re - α₀) - δ ^ 2 := by
    intro x; simp only [vE]; rw [hαdef]; ring
  have hvS₁ : ∀ x ∈ S₁, vE α (t x) = M := by
    intro x hx
    have h1 := Finset.mem_filter.mp hx
    have h0 := (Finset.mem_filter.mp h1.1).2
    rw [hvshift, h0, h1.2, hMdef]
  have hS₁sub : S₁ ⊆ Zfin hF α := by
    intro x hx
    have h1 := (Finset.mem_filter.mp hx).2
    rw [mem_Zfin]
    have : (t x).re - α = d - δ := by rw [hαdef]; linarith
    rw [this, abs_lt]; constructor <;> linarith
  have hlt : ∀ x ∈ Zfin hF α, x ∉ S₁ → vE α (t x) < M := by
    intro x hxα hxS₁
    by_cases hx0 : x ∈ Zfin hF α₀
    · by_cases hxS₀ : x ∈ S₀
      · have hne : (t x).re - α₀ ≠ d := fun h => hxS₁ (Finset.mem_filter.mpr ⟨hxS₀, h⟩)
        have hle := hgapd x hxS₀ hne
        have h0 := (Finset.mem_filter.mp hxS₀).2
        rw [hvshift, h0, hMdef]
        have := mul_le_mul_of_nonneg_left hle hδpos.le
        nlinarith [mul_pos hδpos hη]
      · have hne : vE α₀ (t x) ≠ M₀ := fun h => hxS₀ (Finset.mem_filter.mpr ⟨hx0, h⟩)
        have hle := hgap₀ x hx0 hne
        have hd1 := abs_lt.mp ((mem_Zfin hF).mp hx0)
        have := mul_le_mul_of_nonneg_left hd1.2.le hδpos.le
        rw [hvshift, hMdef]
        nlinarith
    · have hfar : 1 ≤ |(t x).re - α₀| := by
        by_contra h; push Not at h; exact hx0 ((mem_Zfin hF).mpr h)
      have him := hF.im_sq_lt x
      have h3 : (t x).re - α = ((t x).re - α₀) - δ := by rw [hαdef]; ring
      have hge : 1 - δ ≤ |(t x).re - α| := by
        rw [h3]
        have := abs_sub_abs_le_abs_sub ((t x).re - α₀) δ
        rw [abs_of_pos hδpos] at this; linarith
      have h0 : 0 ≤ 1 - δ := by linarith
      have hsq : (1 - δ) ^ 2 ≤ ((t x).re - α) ^ 2 := by
        calc (1 - δ) ^ 2 ≤ |(t x).re - α| ^ 2 := pow_le_pow_left₀ h0 hge 2
          _ = ((t x).re - α) ^ 2 := sq_abs _
      have h15 : 1 / 4 < (1 - δ) ^ 2 := by
        have h1516 : (15 / 16 : ℝ) ≤ 1 - δ := by linarith
        have := pow_le_pow_left₀ (by norm_num) h1516 2
        linarith
      show (t x).im ^ 2 - ((t x).re - α) ^ 2 < M
      linarith
  obtain ⟨ε, hε, hgap⟩ := exists_gap (Zfin hF α) (fun x => vE α (t x)) M
    (fun x hx => by
      by_cases h : x ∈ S₁
      · exact le_of_eq (hvS₁ x h)
      · exact (hlt x hx h).le)
  have hgap' : ∀ x ∈ Zfin hF α, x ∉ S₁ → vE α (t x) ≤ M - ε := by
    intro x hx hxS
    exact hgap x hx (fun h => absurd h (ne_of_lt (hlt x hx hxS)))
  -- common frequency on S₁
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.sqrt (M₀ + d ^ 2) := ⟨_, rfl⟩
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = 2 * |d - δ| * E := ⟨_, rfl⟩
  have hθ : ∀ x ∈ S₁, |thetaE α (t x)| = ω := by
    intro x hx
    have h1 := Finset.mem_filter.mp hx
    have h0 := (Finset.mem_filter.mp h1.1).2
    have hre : (t x).re - α = d - δ := by rw [hαdef]; linarith [h1.2]
    have him : |(t x).im| = E := by
      have : (t x).im ^ 2 = M₀ + d ^ 2 := by
        simp only [vE] at h0; rw [h1.2] at h0; linarith
      rw [← Real.sqrt_sq_eq_abs, this, hEdef]
    simp only [thetaE]
    rw [hωdef, hre, abs_mul, abs_mul, him, abs_neg, _root_.abs_two]
  have hE : 0 < E := by rw [hEdef]; exact Real.sqrt_pos.2 (by nlinarith)
  have hω : 0 < ω := by
    have : 0 < |d - δ| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hδne))
    rw [hωdef]; positivity
  obtain ⟨C, hC0, hC⟩ := tail_bound hF α
  have hposα : ∀ b : ℝ, 0 < b → b ≤ 1 → 0 ≤ (∑' x : ι, gaussHat b α (t x)).re :=
    fun b hb hb1 => hpos b hb hb1 α
  -- the bound tends to 0
  have hB := tendsto_bound 0 (Zfin hF α).card C M ε hMpos hε
  obtain ⟨T, hT⟩ :=
    Filter.eventually_atTop.mp (hB.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  -- choose s with cos(ω s) = −1 and s ≥ max T (1/4)
  obtain ⟨k, hk⟩ := exists_nat_ge (max T (1 / 4) * ω / (2 * π))
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (2 * k + 1) * π / ω := ⟨_, rfl⟩
  have hs_ge : max T (1 / 4) ≤ s := by
    have hk' : max T (1 / 4) * ω ≤ (2 * k + 1) * π := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * π)).mp hk
      nlinarith [Real.pi_pos]
    rw [hsdef, le_div_iff₀ hω]; exact hk'
  have hcos : Real.cos (ω * s) = -1 := by
    have : ω * s = (2 * k + 1) * π := by rw [hsdef]; field_simp
    rw [this]
    have : (2 * (k : ℝ) + 1) * π = π + (k : ℕ) * (2 * π) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hest :=
    re_key_estimate hF hS₁sub hvS₁ hθ hgap' hC hposα s (le_trans (le_max_right _ _) hs_ge)
  rw [hcos] at hest
  have hcard : (1 : ℝ) ≤ S₁.card := by exact_mod_cast Finset.card_pos.mpr ⟨xd, hxdS₁⟩
  have hTs := hT s (le_trans (le_max_left _ _) hs_ge)
  have hexp : 0 < Real.exp (M * s) := Real.exp_pos _
  have e2 : Real.exp (-(ε * s)) * Real.exp (M * s) = Real.exp ((M - ε) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((M + 3 / 4) * s)) * Real.exp (M * s) = Real.exp (-(3 / 4) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have : (S₁.card : ℝ) * Real.exp (M * s)
      ≤ ((Zfin hF α).card * Real.exp (-(ε * s)) + C * Real.exp (-((M + 3 / 4) * s)))
        * Real.exp (M * s) := by
    rw [add_mul, mul_assoc, e2, mul_assoc, e3]; linarith
  have hlt1 : (Zfin hF α).card * Real.exp (-(ε * s)) + C * Real.exp (-((M + 3 / 4) * s)) < 1 := by
    simpa using hTs
  nlinarith

/-- If every `t x` is real, the real part of the trace is nonnegative for every `b > 0` and `α`:
every term is `√(π/b) · exp (−(Re (t x) − α)² / (4b))`. -/
theorem heat_positivity_of_im_eq_zero (hreal : ∀ x : ι, (t x).im = 0) {b : ℝ} (hb : 0 < b)
    (α : ℝ) : 0 ≤ (∑' x : ι, gaussHat b α (t x)).re := by
  rw [trace_eq_ofReal_of_im_eq_zero hreal hb α, Complex.ofReal_re]
  exact RealSideBound.tsum_term_nonneg (γ := fun x : ι => (t x).re) b α

/-- **Criterion (i).** Every `t x` is real iff the real part of the trace is nonnegative for all
`0 < b ≤ 1` and all real `α`. -/
theorem im_eq_zero_iff_heat_positivity (hF : StripFamily t) :
    (∀ x : ι, (t x).im = 0) ↔
      ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (∑' x : ι, gaussHat b α (t x)).re :=
  ⟨fun h _ hb _ α => heat_positivity_of_im_eq_zero h hb α, im_eq_zero_of_heat_positivity hF⟩

/-! ## (g) The two-point form -/

/-- `Rb t b α = Re ∑' x, gaussHat b α (t x)`: the real part of the trace. -/
def Rb (t : ι → ℂ) (b α : ℝ) : ℝ := (∑' x : ι, gaussHat b α (t x)).re

/-- If every `t x` is real, `Rb t b q` is the real sum of positive Gaussians, which is summable. -/
lemma Rb_eq_tsum_of_im_eq_zero (hF : StripFamily t) (hreal : ∀ x : ι, (t x).im = 0) {b : ℝ}
    (hb : 0 < b) (q : ℝ) :
    Summable (fun x : ι => RealSideBound.term b q (t x).re) ∧
      Rb t b q = ∑' x : ι, RealSideBound.term b q (t x).re := by
  refine ⟨RealSideBound.summable_term (γ := fun x : ι => (t x).re) hF.summable_re b hb q, ?_⟩
  unfold Rb
  rw [trace_eq_ofReal_of_im_eq_zero hreal hb q, Complex.ofReal_re]

/-- `W_{ij} = e^{-(i-j)² h²/(4b)}`. -/
def W (b h : ℝ) (i j : ℕ) : ℝ := Real.exp (-((i : ℝ) - j) ^ 2 * h ^ 2 / (4 * b))

/-- The quadratic form of the square Gaussian bank with centres `q₀ + k h`, evaluated on `Rb`. -/
def bankForm (t : ι → ℂ) (b q₀ h : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    a i * a j * W b h i j * Rb t b (q₀ + ((i : ℝ) + j) * h)

lemma psi_mul {b : ℝ} (hb : 0 < b) (h q₀ u : ℝ) (i j : ℕ) :
    Real.exp (-(u - (q₀ + 2 * i * h)) ^ 2 / (8 * b))
        * Real.exp (-(u - (q₀ + 2 * j * h)) ^ 2 / (8 * b))
      = W b h i j * Real.exp (-(u - (q₀ + ((i : ℝ) + j) * h)) ^ 2 / (4 * b)) := by
  unfold W
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The bank is a square: `Σ a_i a_j W_{ij} term(q_{i+j}, u) = √(π/b) (Σ a_i ψ_i(u))²`. -/
lemma bank_eq_square {b : ℝ} (hb : 0 < b) (q₀ h u : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        a i * a j * W b h i j * RealSideBound.term b (q₀ + ((i : ℝ) + j) * h) u
      = Real.sqrt (π / b) *
        (∑ i ∈ range (n + 1), a i * Real.exp (-(u - (q₀ + 2 * i * h)) ^ 2 / (8 * b))) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold RealSideBound.term
  have hp := psi_mul hb h q₀ u i j
  calc a i * a j * W b h i j
        * (Real.sqrt (π / b) * Real.exp (-(u - (q₀ + ((i : ℝ) + j) * h)) ^ 2 / (4 * b)))
      = Real.sqrt (π / b) * (a i * a j)
          * (W b h i j * Real.exp (-(u - (q₀ + ((i : ℝ) + j) * h)) ^ 2 / (4 * b))) := by ring
    _ = _ := by rw [← hp]; ring

/-- If every `t x` is real, every square-bank form is nonnegative. -/
theorem bank_form_nonneg_of_im_eq_zero (hF : StripFamily t) (hreal : ∀ x : ι, (t x).im = 0)
    {b : ℝ} (hb : 0 < b) (q₀ h : ℝ) (n : ℕ) (a : ℕ → ℝ) : 0 ≤ bankForm t b q₀ h n a := by
  unfold bankForm
  have key : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1),
      a i * a j * W b h i j * Rb t b (q₀ + ((i : ℝ) + j) * h)
        = ∑' x : ι, a i * a j * W b h i j
            * RealSideBound.term b (q₀ + ((i : ℝ) + j) * h) (t x).re := by
    intro i _ j _
    rw [(Rb_eq_tsum_of_im_eq_zero hF hreal hb _).2, tsum_mul_left]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => key i hi j hj))]
  have hsum : ∀ i j : ℕ, Summable (fun x : ι =>
      a i * a j * W b h i j * RealSideBound.term b (q₀ + ((i : ℝ) + j) * h) (t x).re) :=
    fun i j => ((Rb_eq_tsum_of_im_eq_zero hF hreal hb _).1).mul_left _
  simp_rw [← Summable.tsum_finsetSum (fun j _ => hsum _ j)]
  rw [← Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hsum i j))]
  refine tsum_nonneg (fun x => ?_)
  rw [bank_eq_square hb q₀ h (t x).re n a]
  positivity

lemma bankForm_one (b q₀ h : ℝ) (a : ℕ → ℝ) :
    bankForm t b q₀ h 1 a
      = a 0 ^ 2 * Rb t b q₀ + 2 * a 0 * a 1 * Real.exp (-h ^ 2 / (4 * b)) * Rb t b (q₀ + h)
        + a 1 ^ 2 * Rb t b (q₀ + 2 * h) := by
  unfold bankForm W
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one]
  have e1 : -((0:ℝ) - 1) ^ 2 * h ^ 2 / (4 * b) = -h ^ 2 / (4 * b) := by ring
  have e2 : -((1:ℝ) - 0) ^ 2 * h ^ 2 / (4 * b) = -h ^ 2 / (4 * b) := by ring
  have e0 : -((0:ℝ) - 0) ^ 2 * h ^ 2 / (4 * b) = 0 := by ring
  have e3 : -((1:ℝ) - 1) ^ 2 * h ^ 2 / (4 * b) = 0 := by ring
  have q1 : q₀ + ((0:ℝ) + 1) * h = q₀ + h := by ring
  have q1' : q₀ + ((1:ℝ) + 0) * h = q₀ + h := by ring
  have q0' : q₀ + ((0:ℝ) + 0) * h = q₀ := by ring
  have q2 : q₀ + ((1:ℝ) + 1) * h = q₀ + 2 * h := by ring
  rw [e1, e2, e0, e3, Real.exp_zero, q1, q1', q0', q2]
  ring

/-- The 2 × 2 algebra: a nonnegative binary quadratic form gives the two-point inequality. -/
lemma two_by_two {r0 r1 r2 W E : ℝ} (hW : 0 < W) (hE : 0 < E) (hWE : W ^ 2 * E = 1)
    (hQ : ∀ x y : ℝ, 0 ≤ x ^ 2 * r0 + 2 * x * y * W * r1 + y ^ 2 * r2) :
    r1 ^ 2 ≤ E * r0 * r2 := by
  have h0 : 0 ≤ r0 := by have := hQ 1 0; simpa using this
  have h2 : 0 ≤ r2 := by have := hQ 0 1; simpa using this
  rcases h0.lt_or_eq with hpos | hzero
  · have h := hQ (W * r1) (-r0)
    have hdet : W ^ 2 * r1 ^ 2 ≤ r0 * r2 := by nlinarith
    calc r1 ^ 2 = (W ^ 2 * E) * r1 ^ 2 := by rw [hWE, one_mul]
      _ = E * (W ^ 2 * r1 ^ 2) := by ring
      _ ≤ E * (r0 * r2) := mul_le_mul_of_nonneg_left hdet hE.le
      _ = E * r0 * r2 := by ring
  · have hr1 : r1 = 0 := by
      by_contra hne
      have hc : W * r1 ≠ 0 := mul_ne_zero hW.ne' hne
      have h := hQ (-(r2 + 1) / (2 * (W * r1))) 1
      rw [← hzero] at h
      have e : 2 * (-(r2 + 1) / (2 * (W * r1))) * 1 * W * r1 = -(r2 + 1) := by field_simp
      nlinarith [e]
    rw [hr1, ← hzero]; simp

/-- If every `t x` is real, the two-point inequality holds at every width `b > 0`, centre `α`
and spacing `h`. -/
theorem twoPoint_of_im_eq_zero (hF : StripFamily t) (hreal : ∀ x : ι, (t x).im = 0) {b : ℝ}
    (hb : 0 < b) (α h : ℝ) :
    Rb t b (α + h) ^ 2 ≤ Real.exp (h ^ 2 / (2 * b)) * Rb t b α * Rb t b (α + 2 * h) := by
  have hWE : Real.exp (-h ^ 2 / (4 * b)) ^ 2 * Real.exp (h ^ 2 / (2 * b)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast
    rw [show (2:ℝ) * (-h ^ 2 / (4 * b)) + h ^ 2 / (2 * b) = 0 by field_simp; ring, Real.exp_zero]
  refine two_by_two (Real.exp_pos _) (Real.exp_pos _) hWE (fun x y => ?_)
  have := bank_form_nonneg_of_im_eq_zero hF hreal hb α h 1 (fun i => if i = 0 then x else y)
  rw [bankForm_one] at this
  simpa using this

/-- If the two-point inequality holds for all `0 < b ≤ 1`, `α`, `h`, and `Rb t b` takes a positive
value at each width `0 < b ≤ 1`, then every `t x` is real. -/
theorem im_eq_zero_of_twoPoint (hF : StripFamily t)
    (hlc : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      Rb t b (α + h) ^ 2 ≤ Real.exp (h ^ 2 / (2 * b)) * Rb t b α * Rb t b (α + 2 * h))
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < Rb t b α₀) :
    ∀ x : ι, (t x).im = 0 := by
  refine im_eq_zero_of_heat_positivity hF (fun b hb hb1 x => ?_)
  obtain ⟨α₀, hα₀⟩ := hseed b hb hb1
  have h := hlc b hb hb1 x ((α₀ - x) / 2)
  have e : x + 2 * ((α₀ - x) / 2) = α₀ := by ring
  rw [e] at h
  have hE := Real.exp_pos (((α₀ - x) / 2) ^ 2 / (2 * b))
  have hsq := sq_nonneg (Rb t b (x + (α₀ - x) / 2))
  have h1 : 0 ≤ Real.exp (((α₀ - x) / 2) ^ 2 / (2 * b)) * (Rb t b x * Rb t b α₀) := by
    have : Real.exp (((α₀ - x) / 2) ^ 2 / (2 * b)) * Rb t b x * Rb t b α₀
        = Real.exp (((α₀ - x) / 2) ^ 2 / (2 * b)) * (Rb t b x * Rb t b α₀) := by ring
    linarith
  have h2 : 0 ≤ Rb t b x * Rb t b α₀ := by
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg hE hneg; linarith
  show 0 ≤ Rb t b x
  by_contra hneg; push Not at hneg
  have := mul_neg_of_neg_of_pos hneg hα₀; linarith

/-- **Criterion (iii).** Given a positive value of `Rb t b` at each width `0 < b ≤ 1`: every `t x`
is real iff the two-point inequality holds for all `0 < b ≤ 1`, `α`, `h`. -/
theorem im_eq_zero_iff_twoPoint (hF : StripFamily t)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < Rb t b α₀) :
    (∀ x : ι, (t x).im = 0) ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      Rb t b (α + h) ^ 2 ≤ Real.exp (h ^ 2 / (2 * b)) * Rb t b α * Rb t b (α + 2 * h) :=
  ⟨fun hreal _ hb _ α h => twoPoint_of_im_eq_zero hF hreal hb α h,
    fun hlc => im_eq_zero_of_twoPoint hF hlc hseed⟩

/-! ## (h) Families closed under complex conjugation -/

/-- Closure under complex conjugation with multiplicity: a permutation `σ` of the index with
`t (σ x) = conj (t x)`. -/
def ConjSymmetric (t : ι → ℂ) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ x : ι, t (σ x) = (starRingEnd ℂ) (t x)

/-- `gaussHat b α (conj z) = conj (gaussHat b α z)` for real `b > 0`, `α`. -/
lemma gaussHat_conj {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) :
    gaussHat b α ((starRingEnd ℂ) z) = (starRingEnd ℂ) (gaussHat b α z) := by
  rw [gaussHat_eq hb, gaussHat_eq hb, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_neg, map_pow, map_sub, map_mul, Complex.conj_ofReal, map_ofNat]

/-- For a conjugation-symmetric family the trace is real. -/
theorem trace_im_eq_zero (hσ : ConjSymmetric t) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    (∑' x : ι, gaussHat b α (t x)).im = 0 := by
  obtain ⟨σ, hσ⟩ := hσ
  rw [← Complex.conj_eq_iff_im, Complex.conj_tsum]
  rw [← σ.tsum_eq (fun x => gaussHat b α (t x))]
  refine tsum_congr (fun x => ?_)
  rw [hσ x, gaussHat_conj hb]

/-- For a conjugation-symmetric family the trace is the real number `Rb t b α`. -/
theorem trace_eq_ofReal_Rb (hσ : ConjSymmetric t) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' x : ι, gaussHat b α (t x) = ((Rb t b α : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Rb]
  · simpa using trace_im_eq_zero hσ hb α

/-- **Criterion (i), stated with `Rb`.** Every `t x` is real iff `Rb t b α ≥ 0` for all
`0 < b ≤ 1` and all real `α`. (For a conjugation-symmetric family `Rb t b α` is the trace itself,
`trace_eq_ofReal_Rb`.) -/
theorem im_eq_zero_iff_Rb_nonneg (hF : StripFamily t) :
    (∀ x : ι, (t x).im = 0) ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ Rb t b α :=
  im_eq_zero_iff_heat_positivity hF

/-- **Criterion (ii), real form.** For a conjugation-symmetric family: every `t x` is real iff
for each `α` there is `C` with `|Rb t b α| ≤ √(π/b) · C` for all `0 < b ≤ 1`. -/
theorem im_eq_zero_iff_abs_Rb_le (hF : StripFamily t) (hσ : ConjSymmetric t) :
    (∀ x : ι, (t x).im = 0) ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      |Rb t b α| ≤ Real.sqrt (π / b) * C := by
  rw [im_eq_zero_iff_trace_bound hF]
  refine forall_congr' (fun α => exists_congr (fun C => forall_congr' (fun _ =>
    forall_congr' (fun hb => forall_congr' (fun _ => ?_)))))
  rw [trace_eq_ofReal_Rb hσ hb α, Complex.norm_real, Real.norm_eq_abs]

/-- `√(π/b) · C = (√π · C) · b^{-1/2}`: the bound in criterion (ii) is a bound `O(b^{-1/2})`. -/
lemma sqrt_pi_div_mul (C : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.sqrt (π / b) * C = Real.sqrt π * C * b ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  ring

end AbstractGaussianCriterion

end
