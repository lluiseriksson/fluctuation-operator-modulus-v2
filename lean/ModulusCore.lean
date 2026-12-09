/-
  ModulusCore.lean
  Standalone zero-Mathlib Lean 4.36.0 core for ARR-2026-1A7WS4SDF0894BPS v2:
    (1) Linearly ordered field interface OrdField (extending Lean.Grind.Field)
        with constructive exact-rational instance QField
    (2) Finite-dimensional Euclidean inner product, symmetric kernels, matrix powers,
        and exact multi-step transfer-matrix dressing bridge for ALL N >= 0 (incl. N = 0)
    (3) Self-contained Perron geometric simplicity (arbitrary eigenvectors) and strict
        separation |mu| < lam for every strictly positive kernel K > 0
    (4) Orthogonal spectral decomposition, fluctuation-sector operator modulus specGap,
        contraction ||K^N u||^2 <= specGap^(2N) ||u||^2, sharpness dichotomy at specGap = 0
        vs specGap > 0, and IsGreatest characterization of squared norm ratios
    (5) Exact symmetric quadratic-form partition split, explicit algebraic threshold N_0^alg
        (via Bernoulli's inequality), PSD zero-threshold (N_0 = 0) factor-2 sharpening,
        unconditional connected-covariance decay for arbitrary observables A, B, and
        concrete rational indefinite witness separating Rayleigh quotient from specGap
-/

namespace FluctuationModulus

open Classical

/-- Linearly ordered commutative field extending Lean 4 core's `Lean.Grind.Field`. -/
class OrdField (F : Type) extends Lean.Grind.Field F, LT F, LE F where
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  zero_lt_one : (0 : F) < 1
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_total : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos : ∀ {a b : F}, (0 : F) < a → (0 : F) < b → (0 : F) < a * b

section FieldBasics

variable {F : Type} [OrdField F]

/-- Natural number embedding into `F`. -/
def natF : Nat → F
  | 0 => 0
  | n + 1 => natF n + 1

theorem lt_asymm_f {a b : F} (h1 : a < b) (h2 : b < a) : False :=
  OrdField.lt_irrefl a (OrdField.lt_trans h1 h2)

theorem ne_of_lt_f {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem ne_of_gt_f {a b : F} (h : b < a) : a ≠ b :=
  fun heq => OrdField.lt_irrefl b (heq ▸ h)

theorem le_refl_f (a : F) : a ≤ a := (OrdField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt_f {a b : F} (h : a < b) : a ≤ b := (OrdField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_trans_f {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt_f (OrdField.lt_trans h1 h2)
    · exact le_of_lt_f h1
  · exact h2

theorem lt_of_le_of_lt_f {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le_f {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h1

theorem le_antisymm_f {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b a).mp h2 with h2 | rfl
    · exact False.elim (lt_asymm_f h1 h2)
    · rfl
  · rfl

theorem le_total_f (a b : F) : a ≤ b ∨ b ≤ a := by
  rcases OrdField.lt_total a b with h | rfl | h
  · exact Or.inl (le_of_lt_f h)
  · exact Or.inl (le_refl_f a)
  · exact Or.inr (le_of_lt_f h)

theorem add_lt_add_right_f {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 := OrdField.add_lt_add_left h c
  have e1 : c + a = a + c := by grind
  have e2 : c + b = b + c := by grind
  rw [e1, e2] at h1; exact h1

theorem add_le_add_left_f {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (OrdField.add_lt_add_left h c)
  · exact le_refl_f _

theorem add_le_add_right_f {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (add_lt_add_right_f h c)
  · exact le_refl_f _

theorem add_le_add_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_f (add_le_add_right_f h1 c) (add_le_add_left_f h2 b)

theorem add_lt_add_f {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrdField.lt_trans (add_lt_add_right_f h1 c) (OrdField.add_lt_add_left h2 b)

theorem add_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h := add_lt_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem add_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  have h := add_le_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem sub_pos_of_lt_f {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := add_lt_add_right_f h (-a)
  have e1 : a + -a = (0 : F) := by grind
  have e2 : b + -a = b - a := by grind
  rw [e1, e2] at h1; exact h1

theorem lt_of_sub_pos_f {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := add_lt_add_right_f h a
  have e1 : (0 : F) + a = a := by grind
  have e2 : (b - a) + a = b := by grind
  rw [e1, e2] at h1; exact h1

theorem sub_nonneg_of_le_f {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (sub_pos_of_lt_f h)
  · have e : a - a = (0 : F) := by grind
    rw [e]; exact le_refl_f 0

theorem le_of_sub_nonneg_f {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  rcases (OrdField.le_iff_lt_or_eq 0 (b - a)).mp h with h | heq
  · exact le_of_lt_f (lt_of_sub_pos_f h)
  · have : a = b := by grind
    rw [this]; exact le_refl_f b

theorem neg_pos_of_neg_f {a : F} (h : a < 0) : (0 : F) < -a := by
  have h1 := sub_pos_of_lt_f h
  have e : (0 : F) - a = -a := by grind
  rw [e] at h1; exact h1

theorem neg_lt_neg_f {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos_f
  have e : -a - -b = b - a := by grind
  rw [e]; exact sub_pos_of_lt_f h

theorem neg_le_neg_f {a b : F} (h : a ≤ b) : -b ≤ -a := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (neg_lt_neg_f h)
  · exact le_refl_f _

theorem neg_nonneg_of_nonpos_f {a : F} (h : a ≤ 0) : (0 : F) ≤ -a := by
  have h1 := neg_le_neg_f h
  have e : -(0 : F) = 0 := by grind
  rw [e] at h1; exact h1

theorem mul_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha | ha
  · rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
    · exact le_of_lt_f (OrdField.mul_pos ha hb)
    · rw [← hb]; have e : a * 0 = (0 : F) := by grind
      rw [e]; exact le_refl_f 0
  · rw [← ha]; have e : (0 : F) * b = 0 := by grind
    rw [e]; exact le_refl_f 0

theorem mul_lt_mul_of_pos_left_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  apply lt_of_sub_pos_f
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact OrdField.mul_pos hc (sub_pos_of_lt_f h)

theorem mul_lt_mul_of_pos_right_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  have h1 := mul_lt_mul_of_pos_left_f h hc
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2] at h1; exact h1

theorem mul_le_mul_of_nonneg_left_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg_f
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact mul_nonneg_f hc (sub_nonneg_of_le_f h)

theorem mul_le_mul_of_nonneg_right_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  have h1 := mul_le_mul_of_nonneg_left_f h hc
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2] at h1; exact h1

theorem mul_le_mul_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) (hc : (0 : F) ≤ c) (hb : (0 : F) ≤ b) :
    a * c ≤ b * d :=
  le_trans_f (mul_le_mul_of_nonneg_right_f h1 hc) (mul_le_mul_of_nonneg_left_f h2 hb)

theorem sq_nonneg_f (a : F) : (0 : F) ≤ a * a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · have hn := neg_pos_of_neg_f h
    have hp := OrdField.mul_pos hn hn
    have e : (-a) * (-a) = a * a := by grind
    rw [e] at hp; exact le_of_lt_f hp
  · have e : (0 : F) * 0 = 0 := by grind
    rw [e]; exact le_refl_f 0
  · exact le_of_lt_f (OrdField.mul_pos h h)

theorem sq_pos_of_ne_zero_f {a : F} (ha : a ≠ 0) : (0 : F) < a * a := by
  rcases OrdField.lt_total a 0 with h | h | h
  · have hn := neg_pos_of_neg_f h
    have hp := OrdField.mul_pos hn hn
    have e : (-a) * (-a) = a * a := by grind
    rw [e] at hp; exact hp
  · exact False.elim (ha h)
  · exact OrdField.mul_pos h h

theorem inv_pos_f {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  have hne : a ≠ 0 := ne_of_gt_f ha
  rcases OrdField.lt_total a⁻¹ 0 with h | h | h
  · have hp := OrdField.mul_pos ha (neg_pos_of_neg_f h)
    have e : a * (-a⁻¹) = -(1 : F) := by grind
    rw [e] at hp
    have h1 : (0 : F) < 1 := OrdField.zero_lt_one
    have h2 := add_pos_f h1 hp
    have e2 : (1 : F) + -(1 : F) = 0 := by grind
    rw [e2] at h2; exact False.elim (OrdField.lt_irrefl 0 h2)
  · have e : a * a⁻¹ = 1 := by grind
    rw [h] at e
    have e0 : a * 0 = (0 : F) := by grind
    rw [e0] at e
    exact False.elim (ne_of_lt_f OrdField.zero_lt_one e)
  · exact h

theorem div_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]; exact OrdField.mul_pos ha (inv_pos_f hb)

theorem div_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]; exact mul_nonneg_f ha (le_of_lt_f (inv_pos_f hb))

theorem div_le_div_of_pos_f {a b c : F} (h : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  have e1 : a / c = a * c⁻¹ := by grind
  have e2 : b / c = b * c⁻¹ := by grind
  rw [e1, e2]; exact mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hc))

theorem div_lt_div_of_pos_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  have e1 : a / c = a * c⁻¹ := by grind
  have e2 : b / c = b * c⁻¹ := by grind
  rw [e1, e2]; exact mul_lt_mul_of_pos_right_f h (inv_pos_f hc)

theorem le_of_mul_le_mul_pos_right_f {a b c : F} (h : a * c ≤ b * c) (hc : (0 : F) < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hc))
  have hne : c ≠ 0 := ne_of_gt_f hc
  have e1 : a * c * c⁻¹ = a := by grind
  have e2 : b * c * c⁻¹ = b := by grind
  rw [e1, e2] at h1; exact h1

theorem lt_of_mul_lt_mul_pos_right_f {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) : a < b := by
  have h1 := mul_lt_mul_of_pos_right_f h (inv_pos_f hc)
  have hne : c ≠ 0 := ne_of_gt_f hc
  have e1 : a * c * c⁻¹ = a := by grind
  have e2 : b * c * c⁻¹ = b := by grind
  rw [e1, e2] at h1; exact h1

theorem div_le_iff_of_pos_f {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f hc)
    have e : a / c * c = a := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_pos_f h hc
    have e : b * c / c = b := by grind
    rw [e] at h1; exact h1

theorem pow_nonneg_f {a : F} (ha : (0 : F) ≤ a) : ∀ N : Nat, (0 : F) ≤ a ^ N
  | 0 => by
    have e : a ^ 0 = (1 : F) := by grind
    rw [e]; exact le_of_lt_f OrdField.zero_lt_one
  | N + 1 => by
    have e : a ^ (N + 1) = a ^ N * a := by grind
    rw [e]; exact mul_nonneg_f (pow_nonneg_f ha N) ha

theorem pow_pos_f {a : F} (ha : (0 : F) < a) : ∀ N : Nat, (0 : F) < a ^ N
  | 0 => by
    have e : a ^ 0 = (1 : F) := by grind
    rw [e]; exact OrdField.zero_lt_one
  | N + 1 => by
    have e : a ^ (N + 1) = a ^ N * a := by grind
    rw [e]; exact OrdField.mul_pos (pow_pos_f ha N) ha

theorem pow_le_pow_f {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : ∀ N : Nat, a ^ N ≤ b ^ N
  | 0 => by
    have e1 : a ^ 0 = (1 : F) := by grind
    have e2 : b ^ 0 = (1 : F) := by grind
    rw [e1, e2]; exact le_refl_f 1
  | N + 1 => by
    have e1 : a ^ (N + 1) = a ^ N * a := by grind
    have e2 : b ^ (N + 1) = b ^ N * b := by grind
    rw [e1, e2]
    exact mul_le_mul_f (pow_le_pow_f ha hab N) hab ha (pow_nonneg_f (le_trans_f ha hab) N)

theorem pow_div_f (a : F) {b : F} (hb : b ≠ 0) : ∀ N : Nat, (a / b) ^ N = a ^ N / b ^ N
  | 0 => by grind
  | N + 1 => by
    have ih := pow_div_f a hb N
    have hbn : b ^ N ≠ 0 := by
      clear ih
      induction N with
      | zero =>
        have : (1 : F) ≠ 0 := ne_of_gt_f OrdField.zero_lt_one
        grind
      | succ k ihk => grind
    have e1 : (a / b) ^ (N + 1) = (a / b) ^ N * (a / b) := by grind
    have e2 : a ^ (N + 1) = a ^ N * a := by grind
    have e3 : b ^ (N + 1) = b ^ N * b := by grind
    rw [e1, ih, e2, e3]
    grind

theorem pow_two_mul_f (a : F) : ∀ N : Nat, a ^ (2 * N) = (a * a) ^ N
  | 0 => by grind
  | N + 1 => by
    have ih := pow_two_mul_f a N
    have e1 : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [e1]
    have e2 : a ^ (2 * N + 2) = a ^ (2 * N) * a * a := by grind
    have e3 : (a * a) ^ (N + 1) = (a * a) ^ N * (a * a) := by grind
    rw [e2, e3, ih]; grind

theorem pow_two_mul_split (a : F) : ∀ N : Nat, a ^ (2 * N) = a ^ N * a ^ N
  | 0 => by grind
  | N + 1 => by
    have ih := pow_two_mul_split a N
    have e1 : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [e1]
    have e2 : a ^ (2 * N + 2) = a ^ (2 * N) * a * a := by grind
    have e3 : a ^ (N + 1) = a ^ N * a := by grind
    rw [e2, e3, ih]; grind

theorem one_pow_f : ∀ N : Nat, (1 : F) ^ N = 1
  | 0 => by grind
  | N + 1 => by
    have ih := one_pow_f N
    have e : (1 : F) ^ (N + 1) = (1 : F) ^ N * 1 := by grind
    rw [e, ih]; grind

theorem two_pos_f : (0 : F) < 2 := by
  have h := add_pos_f (F := F) OrdField.zero_lt_one OrdField.zero_lt_one
  have e : (1 : F) + 1 = 2 := by grind
  rw [e] at h; exact h

theorem natF_nonneg : ∀ n : Nat, (0 : F) ≤ natF n
  | 0 => le_refl_f 0
  | n + 1 => add_nonneg_f (natF_nonneg n) (le_of_lt_f OrdField.zero_lt_one)

theorem natF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natF n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [natF]
    have h0 : (0 : F) ≤ natF k := natF_nonneg k
    have h1 := add_le_add_right_f h0 (1 : F)
    have e0 : (0 : F) + 1 = 1 := by grind
    rw [e0] at h1
    exact lt_of_lt_of_le_f OrdField.zero_lt_one h1

/-- Classical absolute value on `OrdField F`. -/
noncomputable def absF (a : F) : F :=
  if 0 ≤ a then a else -a

/-- Classical max on `OrdField F`. -/
noncomputable def maxF (a b : F) : F :=
  if a ≤ b then b else a

theorem absF_nonneg (a : F) : (0 : F) ≤ absF a := by
  unfold absF
  by_cases h : (0 : F) ≤ a
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rcases le_total_f 0 a with h1 | h1
    · exact False.elim (h h1)
    · exact neg_nonneg_of_nonpos_f h1

theorem absF_of_nonneg {a : F} (h : (0 : F) ≤ a) : absF a = a := by
  unfold absF; simp only [h, ↓reduceIte]

theorem absF_of_neg {a : F} (h : a < 0) : absF a = -a := by
  unfold absF
  have hnot : ¬ ((0 : F) ≤ a) := by
    intro hle
    rcases (OrdField.le_iff_lt_or_eq 0 a).mp hle with hlt | heq
    · exact lt_asymm_f h hlt
    · rw [← heq] at h; exact OrdField.lt_irrefl 0 h
  simp only [hnot, ↓reduceIte]

theorem absF_neg (a : F) : absF (-a) = absF a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · rw [absF_of_neg h, absF_of_nonneg (le_of_lt_f (neg_pos_of_neg_f h))]
  · have e : -(0 : F) = 0 := by grind
    rw [e]
  · have hn : -a < 0 := by
      have h1 := neg_lt_neg_f h
      have e : -(0 : F) = 0 := by grind
      rw [e] at h1; exact h1
    rw [absF_of_nonneg (le_of_lt_f h), absF_of_neg hn]
    grind

theorem le_absF (a : F) : a ≤ absF a := by
  unfold absF
  by_cases h : (0 : F) ≤ a
  · simp only [h, ↓reduceIte]; exact le_refl_f a
  · simp only [h, ↓reduceIte]
    rcases le_total_f 0 a with h1 | h1
    · exact False.elim (h h1)
    · exact le_trans_f h1 (neg_nonneg_of_nonpos_f h1)

theorem neg_le_absF (a : F) : -a ≤ absF a := by
  rw [← absF_neg a]; exact le_absF (-a)

theorem absF_le_iff {a b : F} : absF a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg_f (le_trans_f (neg_le_absF a) h)
      have e : - -a = a := by grind
      rw [e] at h1; exact h1
    · exact le_trans_f (le_absF a) h
  · rintro ⟨h1, h2⟩
    unfold absF
    by_cases h : (0 : F) ≤ a
    · simp only [h, ↓reduceIte]; exact h2
    · simp only [h, ↓reduceIte]
      have h3 := neg_le_neg_f h1
      have e : - -b = b := by grind
      rw [e] at h3; exact h3

theorem absF_sq (a : F) : absF a * absF a = a * a := by
  unfold absF
  by_cases h : (0 : F) ≤ a
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; grind

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  rcases OrdField.lt_total a 0 with ha | rfl | ha
  · rcases OrdField.lt_total b 0 with hb | rfl | hb
    · have hp : (0 : F) < a * b := by
        have h1 := OrdField.mul_pos (neg_pos_of_neg_f ha) (neg_pos_of_neg_f hb)
        have e : (-a) * (-b) = a * b := by grind
        rw [e] at h1; exact h1
      rw [absF_of_nonneg (le_of_lt_f hp), absF_of_neg ha, absF_of_neg hb]; grind
    · have e : a * (0 : F) = 0 := by grind
      rw [e, absF_of_nonneg (le_refl_f 0)]; grind
    · have hn : a * b < 0 := by
        have h1 := OrdField.mul_pos (neg_pos_of_neg_f ha) hb
        have h2 := neg_lt_neg_f h1
        have e1 : -((-a) * b) = a * b := by grind
        have e2 : -(0 : F) = 0 := by grind
        rw [e1, e2] at h2; exact h2
      rw [absF_of_neg hn, absF_of_neg ha, absF_of_nonneg (le_of_lt_f hb)]; grind
  · have e : (0 : F) * b = 0 := by grind
    rw [e, absF_of_nonneg (le_refl_f 0)]; grind
  · rcases OrdField.lt_total b 0 with hb | rfl | hb
    · have hn : a * b < 0 := by
        have h1 := OrdField.mul_pos ha (neg_pos_of_neg_f hb)
        have h2 := neg_lt_neg_f h1
        have e1 : -(a * (-b)) = a * b := by grind
        have e2 : -(0 : F) = 0 := by grind
        rw [e1, e2] at h2; exact h2
      rw [absF_of_neg hn, absF_of_nonneg (le_of_lt_f ha), absF_of_neg hb]; grind
    · have e : a * (0 : F) = 0 := by grind
      rw [e, absF_of_nonneg (le_refl_f 0)]; grind
    · rw [absF_of_nonneg (le_of_lt_f (OrdField.mul_pos ha hb)),
          absF_of_nonneg (le_of_lt_f ha), absF_of_nonneg (le_of_lt_f hb)]

theorem absF_add_le (a b : F) : absF (a + b) ≤ absF a + absF b := by
  rw [absF_le_iff]
  constructor
  · have h1 := add_le_add_f (neg_le_absF a) (neg_le_absF b)
    have h2 := neg_le_neg_f h1
    have e : -(-a + -b) = a + b := by grind
    rw [e] at h2; exact h2
  · exact add_le_add_f (le_absF a) (le_absF b)

theorem absF_pos_iff {a : F} : (0 : F) < absF a ↔ a ≠ 0 := by
  constructor
  · intro h heq
    rw [heq, absF_of_nonneg (le_refl_f 0)] at h
    exact OrdField.lt_irrefl 0 h
  · intro hne
    rcases OrdField.lt_total a 0 with h | h | h
    · rw [absF_of_neg h]; exact neg_pos_of_neg_f h
    · exact False.elim (hne h)
    · rw [absF_of_nonneg (le_of_lt_f h)]; exact h

theorem absF_zero : absF (0 : F) = 0 := absF_of_nonneg (le_refl_f 0)

theorem absF_pow (a : F) : ∀ N : Nat, absF (a ^ N) = (absF a) ^ N
  | 0 => by
    have e1 : a ^ 0 = (1 : F) := by grind
    have e2 : (absF a) ^ 0 = (1 : F) := by grind
    rw [e1, e2, absF_of_nonneg (le_of_lt_f OrdField.zero_lt_one)]
  | N + 1 => by
    have e1 : a ^ (N + 1) = a ^ N * a := by grind
    have e2 : (absF a) ^ (N + 1) = (absF a) ^ N * absF a := by grind
    rw [e1, e2, absF_mul, absF_pow a N]

theorem le_maxF_left (a b : F) : a ≤ maxF a b := by
  unfold maxF
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact le_refl_f a

theorem le_maxF_right (a b : F) : b ≤ maxF a b := by
  unfold maxF
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact le_refl_f b
  · simp only [h, ↓reduceIte]
    rcases le_total_f a b with h1 | h1
    · exact False.elim (h h1)
    · exact h1

theorem maxF_le {a b c : F} (ha : a ≤ c) (hb : b ≤ c) : maxF a b ≤ c := by
  unfold maxF
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact hb
  · simp only [h, ↓reduceIte]; exact ha

theorem maxF_lt {a b c : F} (ha : a < c) (hb : b < c) : maxF a b < c := by
  unfold maxF
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact hb
  · simp only [h, ↓reduceIte]; exact ha

theorem maxF_eq_left_or_right (a b : F) : maxF a b = a ∨ maxF a b = b := by
  by_cases h : a ≤ b
  · right; unfold maxF; simp only [h, ↓reduceIte]
  · left; unfold maxF; simp only [h, ↓reduceIte]

end FieldBasics

/-! ### Constructive Exact-Rational Field `QField` (Consistency Witness for `OrdField`) -/

/-- Raw exact rational pairs `(num, den)` with `den > 0`. -/
structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

private def qEq (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

/-- Quotient rational field `QField`, constructively witnessing `OrdField`. -/
def QField : Type := Quot qEq

namespace QField

def ofInt (z : Int) : QField := Quot.mk qEq ⟨z, 1, by omega⟩
def ofRat (p q : Int) (hq : 0 < q) : QField := Quot.mk qEq ⟨p, q, hq⟩

private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

private def qInvRaw (a : QRaw) : QRaw :=
  if h1 : 0 < a.num then ⟨a.den, a.num, h1⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private def qAdd : QField → QField → QField :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEq (qAddRaw a b)) (by
      intro b1 b2 hb; apply Quot.sound; unfold qEq qAddRaw at *; dsimp; grind))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      apply Quot.sound; unfold qEq qAddRaw at *; dsimp; grind)

private def qMul : QField → QField → QField :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEq (qMulRaw a b)) (by
      intro b1 b2 hb; apply Quot.sound; unfold qEq qMulRaw at *; dsimp; grind))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      apply Quot.sound; unfold qEq qMulRaw at *; dsimp; grind)

private def qNeg : QField → QField :=
  Quot.lift (fun a => Quot.mk qEq (qNegRaw a)) (by
    intro a1 a2 ha; apply Quot.sound; unfold qEq qNegRaw at *; dsimp; grind)

private def qInv : QField → QField :=
  Quot.lift (fun a => Quot.mk qEq (qInvRaw a)) (by
    intro a b hab
    have hab' : a.num * b.den = b.num * a.den := hab
    have had := a.den_pos
    have hbd := b.den_pos
    apply Quot.sound
    unfold qEq qInvRaw
    split <;> rename_i h1
    · have hbpos : 0 < b.num := by
        have : 0 < b.num * a.den := by rw [← hab']; exact Int.mul_pos h1 hbd
        exact Classical.byContradiction fun hnb => by
          have : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [hbpos, ↓reduceDIte]; grind
    · split <;> rename_i h2
      · have hbn1 : ¬ (0 < b.num) := by
          intro hbp
          have : 0 < a.num * b.den := by rw [hab']; exact Int.mul_pos hbp had
          have : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
        have hbn2 : b.num < 0 := by
          have : b.num * a.den < 0 := by
            rw [← hab']
            have := Int.mul_pos (show 0 < -a.num by omega) hbd
            grind
          exact Classical.byContradiction fun hnb => by
            have : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
            omega
        simp only [hbn1, hbn2, ↓reduceDIte]; grind
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          have : b.num * a.den = 0 := by rw [← hab', ha0]; simp
          rcases Int.mul_eq_zero.mp this with h | h
          · exact h
          · omega
        simp [hb0])

private def qLt : QField → QField → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => a.num * b.den < b.num * a.den) (by
      intro b1 b2 hb
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      have h1 := b1.den_pos; have h2 := b2.den_pos
      apply propext; constructor <;> intro hlt
      · have hm := Int.mul_lt_mul_of_pos_right hlt h2
        have e1 : a.num * b1.den * b2.den = (a.num * b2.den) * b1.den := by grind
        have e2 : b1.num * a.den * b2.den = (b2.num * a.den) * b1.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)
      · have hm := Int.mul_lt_mul_of_pos_right hlt h1
        have e1 : a.num * b2.den * b1.den = (a.num * b1.den) * b2.den := by grind
        have e2 : b2.num * a.den * b1.den = (b1.num * a.den) * b2.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have h1 := a1.den_pos; have h2 := a2.den_pos
      apply propext; constructor <;> intro hlt
      · have hm := Int.mul_lt_mul_of_pos_right hlt h2
        have e1 : a1.num * b.den * a2.den = (a2.num * b.den) * a1.den := by grind
        have e2 : b.num * a1.den * a2.den = (b.num * a2.den) * a1.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)
      · have hm := Int.mul_lt_mul_of_pos_right hlt h1
        have e1 : a2.num * b.den * a1.den = (a1.num * b.den) * a2.den := by grind
        have e2 : b.num * a2.den * a1.den = (b.num * a1.den) * a2.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega))

private def qPowNat (x : QField) : Nat → QField
  | 0 => ofInt 1
  | n + 1 => qMul (qPowNat x n) x

private def qPowInt (x : QField) : Int → QField
  | .ofNat n => qPowNat x n
  | .negSucc n => qInv (qPowNat x (n + 1))

instance : Zero QField := ⟨ofInt 0⟩
instance : One QField := ⟨ofInt 1⟩
instance : Add QField := ⟨qAdd⟩
instance : Mul QField := ⟨qMul⟩
instance : Neg QField := ⟨qNeg⟩
instance : Sub QField := ⟨fun x y => qAdd x (qNeg y)⟩
instance : Inv QField := ⟨qInv⟩
instance : Div QField := ⟨fun x y => qMul x (qInv y)⟩
instance : HPow QField Nat QField := ⟨qPowNat⟩
instance : HPow QField Int QField := ⟨qPowInt⟩
instance : NatCast QField := ⟨fun n => ofInt n⟩
instance : IntCast QField := ⟨ofInt⟩
instance : OfNat QField n := ⟨ofInt n⟩
instance : SMul Nat QField := ⟨fun n x => qMul (ofInt n) x⟩
instance : SMul Int QField := ⟨fun z x => qMul (ofInt z) x⟩
instance : LT QField := ⟨qLt⟩
instance : LE QField := ⟨fun x y => qLt x y ∨ x = y⟩

instance instOrdFieldQField : OrdField QField where
  add_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  mul_one := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  one_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw qMulRaw; dsimp; grind)
  right_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw qMulRaw; dsimp; grind)
  zero_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  mul_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => Quot.sound (by unfold qEq qAddRaw; dsimp; omega)
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qAddRaw qNegRaw; dsimp; grind)
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun k x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw qNegRaw; dsimp; grind)
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun _ => rfl
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := fun h => by
    have hlt : (0 : QField) < 1 := by change (0 : Int) * 1 < 1 * 1; omega
    have h0 : (0 : QField) < 0 := Eq.subst (motive := fun x => (0 : QField) < x) h.symm hlt
    exact Int.lt_irrefl _ h0
  inv_zero := rfl
  mul_inv_cancel := fun {x} hx => Quot.inductionOn x (fun a ha => by
    have hnz : a.num ≠ 0 := by
      intro h0; apply ha; exact Quot.sound (by unfold qEq; dsimp; grind)
    apply Quot.sound; unfold qEq qMulRaw qInvRaw
    split <;> rename_i h1
    · dsimp; grind
    · split <;> rename_i h2
      · dsimp; grind
      · omega) hx
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun x k => by
    cases k with
    | ofNat n =>
        cases n with
        | zero => exact Quot.sound (by unfold qEq qInvRaw; dsimp)
        | succ m => rfl
    | negSucc m =>
        change qPowNat x (m + 1) = qInv (qInv (qPowNat x (m + 1)))
        generalize qPowNat x (m + 1) = y
        refine Quot.inductionOn y fun a => Quot.sound ?_
        unfold qInvRaw
        split <;> rename_i h1
        · have hd := a.den_pos; simp [hd, qEq]
        · split <;> rename_i h2
          · have hd := a.den_pos
            have h1' : ¬ (0 < -a.den) := by omega
            have h2' : -a.den < 0 := by omega
            simp only [h1', h2', ↓reduceDIte, qEq]; grind
          · have ha0 : a.num = 0 := by omega
            simp [qEq, ha0]
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  zero_lt_one := by change (0 : Int) * 1 < 1 * 1; omega
  lt_irrefl := fun x => Quot.inductionOn x fun a => Int.lt_irrefl _
  lt_trans := fun {x y z} => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    intro h1 h2
    change a.num * b.den < b.num * a.den at h1
    change b.num * c.den < c.num * b.den at h2
    change a.num * c.den < c.num * a.den
    have ha := a.den_pos; have hb := b.den_pos; have hc := c.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hc
    have m2 := Int.mul_lt_mul_of_pos_right h2 ha
    have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
    have eq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by grind
    have eq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by grind
    rw [eq1] at m1
    have m3 := Int.lt_trans m1 m2
    rw [eq2, eq3] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (by omega)
  lt_total := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    change a.num * b.den < b.num * a.den ∨ Quot.mk qEq a = Quot.mk qEq b ∨ b.num * a.den < a.num * b.den
    rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quot.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := fun {x y} h z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z fun c hlt => by
    change a.num * b.den < b.num * a.den at hlt
    change (c.num * a.den + a.num * c.den) * (c.den * b.den) <
           (c.num * b.den + b.num * c.den) * (c.den * a.den)
    have hcc : 0 < c.den * c.den := Int.mul_pos c.den_pos c.den_pos
    have hm := Int.mul_lt_mul_of_pos_right hlt hcc
    have e1 : a.num * b.den * (c.den * c.den) + c.num * a.den * c.den * b.den =
              (c.num * a.den + a.num * c.den) * (c.den * b.den) := by grind
    have e2 : b.num * a.den * (c.den * c.den) + c.num * a.den * c.den * b.den =
              (c.num * b.den + b.num * c.den) * (c.den * a.den) := by grind
    have hadd := Int.add_lt_add_right hm (c.num * a.den * c.den * b.den)
    rw [e1, e2] at hadd; exact hadd)) h
  mul_pos := fun {x y} => Quot.inductionOn x fun a => Quot.inductionOn y fun b ha hb => by
    change (0 : Int) * a.den < a.num * 1 at ha
    change (0 : Int) * b.den < b.num * 1 at hb
    change (0 : Int) * (a.den * b.den) < (a.num * b.num) * 1
    have ha' : 0 < a.num := by omega
    have hb' : 0 < b.num := by omega
    have := Int.mul_pos ha' hb'
    omega

end QField

/-! ### Finite Sums, Inner Product, Matrices, Powers, and Exact Dressing Bridge -/

section LinearAlgebra

variable {F : Type} [OrdField F]

/-- Finite sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    grind

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_le {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    simp only [finSum]
    exact add_le_add_f (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum n f := by
  have h1 := finSum_le (f := fun _ => (0 : F)) (g := f) h
  rw [finSum_zero] at h1; exact h1

theorem finSum_pos_of_nonneg_exists_pos {n : Nat} {f : Fin n → F}
    (hnn : ∀ i, (0 : F) ≤ f i) (i0 : Fin n) (hpos : (0 : F) < f i0) :
    (0 : F) < finSum n f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : i0.val = k
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [heq] at hpos
      have hs := finSum_nonneg (fun i : Fin k => hnn i.castSucc)
      have h1 := add_le_add_right_f hs (f ⟨k, Nat.lt_succ_self k⟩)
      have e : (0 : F) + f ⟨k, Nat.lt_succ_self k⟩ = f ⟨k, Nat.lt_succ_self k⟩ := by grind
      rw [e] at h1
      exact lt_of_lt_of_le_f hpos h1
    · have hlt : i0.val < k := by omega
      have h1 := ih (fun i => hnn i.castSucc) ⟨i0.val, hlt⟩ hpos
      have h2 := add_le_add_left_f (hnn ⟨k, Nat.lt_succ_self k⟩) (finSum k (fun i => f i.castSucc))
      have e : finSum k (fun i => f i.castSucc) + 0 = finSum k (fun i => f i.castSucc) := by grind
      rw [e] at h2
      exact lt_of_lt_of_le_f h1 h2

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hnn : ∀ i, (0 : F) ≤ f i) (hzero : finSum n f = 0) :
    ∀ i, f i = 0 := by
  intro i
  rcases (OrdField.le_iff_lt_or_eq 0 (f i)).mp (hnn i) with hpos | heq
  · have hp := finSum_pos_of_nonneg_exists_pos hnn i hpos
    rw [hzero] at hp
    exact False.elim (OrdField.lt_irrefl 0 hp)
  · exact heq.symm

theorem absF_finSum_le {n : Nat} (f : Fin n → F) :
    absF (finSum n f) ≤ finSum n (fun i => absF (f i)) := by
  induction n with
  | zero => simp only [finSum, absF_zero]; exact le_refl_f 0
  | succ k ih =>
    simp only [finSum]
    exact le_trans_f (absF_add_le _ _) (add_le_add_right_f (ih (fun i => f i.castSucc)) _)

theorem finSum_single {n : Nat} (i0 : Fin n) (c : F) :
    finSum n (fun i => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finSum]
    by_cases hlast : i0.val = k
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst heq
      have h0 : finSum k (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro h; have := congrArg Fin.val h; simp [Fin.castSucc] at this; omega
          simp only [hne, ↓reduceIte]
      rw [h0]; simp only [↓reduceIte]; grind
    · have hlt : i0.val < k := by omega
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro h; have := congrArg Fin.val h; exact hlast this.symm
      simp only [hne_last, ↓reduceIte]
      have hcast : ∀ i : Fin k, (i.castSucc = i0) ↔ (i = ⟨i0.val, hlt⟩) := by
        intro i; constructor <;> intro h
        · exact Fin.ext (by have := congrArg Fin.val h; simp [Fin.castSucc] at this; exact this)
        · exact Fin.ext (by have := congrArg Fin.val h; simp [Fin.castSucc]; exact this)
      have hcongr : finSum k (fun i : Fin k => if i.castSucc = i0 then c else 0) =
                    finSum k (fun i : Fin k => if i = ⟨i0.val, hlt⟩ then c else 0) := by
        apply finSum_congr; intro i
        have hi_iff := hcast i
        split <;> split <;> first | rfl | (exfalso; exact ‹¬ _› (hi_iff.mp ‹_›)) | (exfalso; exact ‹¬ _› (hi_iff.mpr ‹_›))
      rw [hcongr, ih ⟨i0.val, hlt⟩]; grind

/-- Reindexing a finite sum along an involution `inv : Fin n → Fin n`. -/
theorem finSum_invol {n : Nat} (inv : Fin n → Fin n) (hinv : ∀ i, inv (inv i) = i)
    (f : Fin n → F) :
    finSum n (fun i => f (inv i)) = finSum n f := by
  have hterm : ∀ i : Fin n, f (inv i) = finSum n (fun j => if inv i = j then f j else 0) := by
    intro i
    symm
    have h1 := finSum_single (i0 := inv i) (c := f (inv i))
    have hc : finSum n (fun j => if inv i = j then f j else 0) =
              finSum n (fun j => if j = inv i then f (inv i) else 0) := by
      apply finSum_congr; intro j
      by_cases hj : j = inv i
      · subst hj; simp
      · have hj' : inv i ≠ j := fun h => hj h.symm
        simp only [hj, hj', ↓reduceIte]
    rw [hc, h1]
  calc finSum n (fun i => f (inv i))
      = finSum n (fun i => finSum n (fun j => if inv i = j then f j else 0)) :=
          finSum_congr hterm
    _ = finSum n (fun j => finSum n (fun i => if inv i = j then f j else 0)) :=
          finSum_comm _
    _ = finSum n f := by
          apply finSum_congr; intro j
          have hc : finSum n (fun i => if inv i = j then f j else 0) =
                    finSum n (fun i => if i = inv j then f j else 0) := by
            apply finSum_congr; intro i
            have hiff : inv i = j ↔ i = inv j := by
              constructor
              · intro h; rw [← h, hinv]
              · intro h; rw [h, hinv]
            split <;> split <;> first | rfl | (exfalso; exact ‹¬ _› (hiff.mp ‹_›)) | (exfalso; exact ‹¬ _› (hiff.mpr ‹_›))
          rw [hc, finSum_single]

/-- Existence of a maximizer on `Fin n` for `n > 0`. -/
theorem fin_exists_max {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i ≤ f i0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact le_refl_f _
    | succ m =>
      obtain ⟨j0, hj0⟩ := ih (by omega) (fun i => f i.castSucc)
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      rcases le_total_f (f j0.castSucc) (f last) with hle | hle
      · refine ⟨last, fun i => ?_⟩
        by_cases hl : i.val = m + 1
        · have : i = last := Fin.ext hl
          rw [this]; exact le_refl_f _
        · have hlt : i.val < m + 1 := by omega
          exact le_trans_f (hj0 ⟨i.val, hlt⟩) hle
      · refine ⟨j0.castSucc, fun i => ?_⟩
        by_cases hl : i.val = m + 1
        · have : i = last := Fin.ext hl
          rw [this]; exact hle
        · have hlt : i.val < m + 1 := by omega
          exact hj0 ⟨i.val, hlt⟩

/-- Maximum value of `f : Fin n → F` (returns `0` when `n = 0`). -/
noncomputable def finMax : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | 1, f => f ⟨0, by omega⟩
  | k + 2, f => maxF (finMax (k + 1) (fun i => f i.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)

theorem le_finMax {n : Nat} (f : Fin n → F) (i : Fin n) : f i ≤ finMax n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero =>
      have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact le_refl_f _
    | succ m =>
      simp only [finMax]
      by_cases hl : i.val = m + 1
      · have : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hl
        rw [this]; exact le_maxF_right _ _
      · have hlt : i.val < m + 1 := by omega
        exact le_trans_f (ih (fun j => f j.castSucc) ⟨i.val, hlt⟩) (le_maxF_left _ _)

theorem finMax_le {n : Nat} (hn : 0 < n) {f : Fin n → F} {c : F}
    (h : ∀ i, f i ≤ c) : finMax n f ≤ c := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h ⟨0, by omega⟩
    | succ m =>
      simp only [finMax]
      exact maxF_le (ih (by omega) (fun i => h i.castSucc)) (h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

theorem finMax_lt {n : Nat} (hn : 0 < n) {f : Fin n → F} {c : F}
    (h : ∀ i, f i < c) : finMax n f < c := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h ⟨0, by omega⟩
    | succ m =>
      simp only [finMax]
      exact maxF_lt (ih (by omega) (fun i => h i.castSucc)) (h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

theorem finMax_attained {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    ∃ i : Fin n, finMax n f = f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨⟨0, by omega⟩, rfl⟩
    | succ m =>
      simp only [finMax]
      rcases maxF_eq_left_or_right
        (finMax (m + 1) (fun i => f i.castSucc))
        (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) with heq | heq
      · rw [heq]
        obtain ⟨j, hj⟩ := ih (by omega) (fun i => f i.castSucc)
        exact ⟨j.castSucc, hj⟩
      · exact ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, heq⟩

/-- Euclidean inner product on `Fin n → F`. -/
def inner {n : Nat} (u v : Fin n → F) : F :=
  finSum n (fun i => u i * v i)

/-- Squared Euclidean norm on `Fin n → F`. -/
def normSq {n : Nat} (u : Fin n → F) : F :=
  inner u u

/-- Matrix-vector action `(K u)(x) = Σ_y K(x,y) u(y)`. -/
def matVec {n : Nat} (K : Fin n → Fin n → F) (u : Fin n → F) : Fin n → F :=
  fun x => finSum n (fun y => K x y * u y)

/-- Iterated matrix-vector action `K^N u`. -/
def matPowAct {n : Nat} (K : Fin n → Fin n → F) : Nat → (Fin n → F) → (Fin n → F)
  | 0, u => u
  | N + 1, u => matVec K (matPowAct K N u)

/-- Pointwise dressing `(dress s A)(x) = s(x) * A(x)`. -/
def dress {n : Nat} (s A : Fin n → F) : Fin n → F :=
  fun x => s x * A x

/-- Constant-one observable. -/
def constOne (n : Nat) : Fin n → F := fun _ => 1

/-- Exact `(N+1)`-slice Gibbs path sum `Σ_{X_0,...,X_N} A(X_0) B(X_N) W_N(X)` for ALL `N >= 0`,
    where `W_0(x_0) = w(x_0)` and `W_{N+1}(X, x_{N+1}) = W_N(X) * J(X_N, x_{N+1}) * w(x_{N+1})`. -/
def pathSum {n : Nat} (J : Fin n → Fin n → F) (w : Fin n → F) :
    Nat → (Fin n → F) → (Fin n → F) → F
  | 0, A, B => finSum n (fun x => A x * B x * w x)
  | N + 1, A, B =>
      pathSum J w N A (fun y => finSum n (fun z => J y z * w z * B z))

/-- Symmetrized transfer kernel `K(x,y) = s(x) * J(x,y) * s(y)`. -/
def symKernel {n : Nat} (J : Fin n → Fin n → F) (s : Fin n → F) : Fin n → Fin n → F :=
  fun x y => s x * J x y * s y

theorem inner_comm {n : Nat} (u v : Fin n → F) : inner u v = inner v u := by
  unfold inner
  apply finSum_congr; intro i; grind

theorem inner_add_left {n : Nat} (u v w : Fin n → F) :
    inner (fun i => u i + v i) w = inner u w + inner v w := by
  unfold inner
  rw [← finSum_add]
  apply finSum_congr; intro i; grind

theorem inner_add_right {n : Nat} (u v w : Fin n → F) :
    inner u (fun i => v i + w i) = inner u v + inner u w := by
  rw [inner_comm, inner_add_left, inner_comm v u, inner_comm w u]

theorem inner_sub_left {n : Nat} (u v w : Fin n → F) :
    inner (fun i => u i - v i) w = inner u w - inner v w := by
  unfold inner
  rw [← finSum_sub]
  apply finSum_congr; intro i; grind

theorem inner_sub_right {n : Nat} (u v w : Fin n → F) :
    inner u (fun i => v i - w i) = inner u v - inner u w := by
  rw [inner_comm, inner_sub_left, inner_comm v u, inner_comm w u]

theorem inner_smul_left {n : Nat} (c : F) (u v : Fin n → F) :
    inner (fun i => c * u i) v = c * inner u v := by
  unfold inner
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; grind

theorem inner_smul_right {n : Nat} (c : F) (u v : Fin n → F) :
    inner u (fun i => c * v i) = c * inner u v := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem normSq_nonneg {n : Nat} (u : Fin n → F) : (0 : F) ≤ normSq u :=
  finSum_nonneg (fun i => sq_nonneg_f (u i))

theorem normSq_pos_of_exists_ne_zero {n : Nat} {u : Fin n → F} (i0 : Fin n) (hi : u i0 ≠ 0) :
    (0 : F) < normSq u :=
  finSum_pos_of_nonneg_exists_pos (fun i => sq_nonneg_f (u i)) i0 (sq_pos_of_ne_zero_f hi)

theorem normSq_eq_zero_iff {n : Nat} (u : Fin n → F) :
    normSq u = 0 ↔ ∀ i, u i = 0 := by
  constructor
  · intro h i
    have hsq := finSum_eq_zero_of_nonneg (fun j => sq_nonneg_f (u j)) h i
    exact Classical.byContradiction fun hne => ne_of_gt_f (sq_pos_of_ne_zero_f hne) hsq
  · intro h
    unfold normSq inner
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_zero n
    · intro i; rw [h i]; grind

theorem normSq_smul {n : Nat} (c : F) (u : Fin n → F) :
    normSq (fun i => c * u i) = (c * c) * normSq u := by
  unfold normSq
  rw [inner_smul_left, inner_smul_right]; grind

/-- Cauchy-Schwarz inequality over `OrdField F` (square-root-free). -/
theorem cauchy_schwarz_sq {n : Nat} (u v : Fin n → F) :
    inner u v * inner u v ≤ normSq u * normSq v := by
  by_cases hv : normSq v = 0
  · have hv0 := (normSq_eq_zero_iff v).mp hv
    have huv : inner u v = 0 := by
      unfold inner
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_zero n
      · intro i; rw [hv0 i]; grind
    rw [huv, hv]
    have e1 : (0 : F) * 0 = 0 := by grind
    have e2 : normSq u * 0 = 0 := by grind
    rw [e1, e2]; exact le_refl_f 0
  · have hvpos : (0 : F) < normSq v := by
      rcases (OrdField.le_iff_lt_or_eq 0 (normSq v)).mp (normSq_nonneg v) with h | h
      · exact h
      · exact False.elim (hv h.symm)
    let a := normSq v
    let b := inner u v
    let w : Fin n → F := fun i => a * u i - b * v i
    have hw : (0 : F) ≤ normSq w := normSq_nonneg w
    have hexp : normSq w = a * (normSq u * normSq v - inner u v * inner u v) := by
      unfold normSq w
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      rw [inner_comm v u]
      change a * (a * normSq u) - a * (b * inner u v) - (b * (a * inner u v) - b * (b * normSq v)) =
             a * (normSq u * normSq v - inner u v * inner u v)
      dsimp [a, b]; grind
    rw [hexp] at hw
    apply le_of_sub_nonneg_f
    have hmul : (0 : F) * a ≤ (normSq u * normSq v - inner u v * inner u v) * a := by
      have e0 : (0 : F) * a = 0 := by grind
      have e1 : (normSq u * normSq v - inner u v * inner u v) * a =
                a * (normSq u * normSq v - inner u v * inner u v) := by grind
      rw [e0, e1]; exact hw
    exact le_of_mul_le_mul_pos_right_f hmul hvpos

theorem matVec_add {n : Nat} (K : Fin n → Fin n → F) (u v : Fin n → F) :
    matVec K (fun i => u i + v i) = fun i => matVec K u i + matVec K v i := by
  funext x; unfold matVec
  rw [← finSum_add]
  apply finSum_congr; intro y; grind

theorem matVec_smul {n : Nat} (K : Fin n → Fin n → F) (c : F) (u : Fin n → F) :
    matVec K (fun i => c * u i) = fun i => c * matVec K u i := by
  funext x; unfold matVec
  rw [← finSum_mul_left]
  apply finSum_congr; intro y; grind

theorem matPowAct_add {n : Nat} (K : Fin n → Fin n → F) (N : Nat) (u v : Fin n → F) :
    matPowAct K N (fun i => u i + v i) = fun i => matPowAct K N u i + matPowAct K N v i := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [matPowAct, ih, matVec_add]

theorem matPowAct_smul {n : Nat} (K : Fin n → Fin n → F) (N : Nat) (c : F) (u : Fin n → F) :
    matPowAct K N (fun i => c * u i) = fun i => c * matPowAct K N u i := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [matPowAct, ih, matVec_smul]

theorem matPowAct_eigen {n : Nat} {K : Fin n → Fin n → F} {u : Fin n → F} {μ : F}
    (heig : matVec K u = fun i => μ * u i) :
    ∀ N : Nat, matPowAct K N u = fun i => μ ^ N * u i
  | 0 => by
    funext i; simp only [matPowAct]; grind
  | N + 1 => by
    simp only [matPowAct, matPowAct_eigen heig N, matVec_smul, heig]
    funext i; grind

/-- **Theorem 1 (`matVec_symm`)**: Symmetry of a symmetric kernel under the Euclidean pairing. -/
theorem matVec_symm {n : Nat} {K : Fin n → Fin n → F}
    (hsym : ∀ x y, K x y = K y x) (u v : Fin n → F) :
    inner u (matVec K v) = inner (matVec K u) v := by
  unfold inner matVec
  calc finSum n (fun x => u x * finSum n (fun y => K x y * v y))
      = finSum n (fun x => finSum n (fun y => u x * (K x y * v y))) :=
          finSum_congr (fun x => (finSum_mul_left (u x) _).symm)
    _ = finSum n (fun y => finSum n (fun x => u x * (K x y * v y))) :=
          finSum_comm _
    _ = finSum n (fun y => finSum n (fun x => (K y x * u x) * v y)) := by
          apply finSum_congr; intro y; apply finSum_congr; intro x
          rw [hsym x y]; grind
    _ = finSum n (fun y => finSum n (fun x => K y x * u x) * v y) :=
          finSum_congr (fun y => finSum_mul_right _ (v y))

/-- **Theorem 2 (`matPowAct_symm`)**: Iterated self-adjointness `<u, K^N v> = <K^N u, v>` for all `N >= 0`. -/
theorem matPowAct_symm {n : Nat} {K : Fin n → Fin n → F}
    (hsym : ∀ x y, K x y = K y x) (N : Nat) (u v : Fin n → F) :
    inner u (matPowAct K N v) = inner (matPowAct K N u) v := by
  induction N generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [matPowAct]
    rw [matVec_symm hsym, ih]
    have hcomm : ∀ m w, matPowAct K m (matVec K w) = matVec K (matPowAct K m w) := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ j ihj =>
        intro w; simp only [matPowAct, ihj w]
    rw [hcomm k u]

/-- **Theorem 3 (`dressing_bridge_all_N`)**: Exact transfer-matrix dressing bridge for EVERY `N >= 0`
    (including `N = 0`, where boundary weight `w = s^2` enters once). -/
theorem dressing_bridge_all_N {n : Nat} (J : Fin n → Fin n → F) (s : Fin n → F)
    (N : Nat) (A B : Fin n → F) :
    pathSum J (fun x => s x * s x) N A B =
    inner (dress s A) (matPowAct (symKernel J s) N (dress s B)) := by
  induction N generalizing B with
  | zero =>
    simp only [pathSum, matPowAct, inner, dress]
    apply finSum_congr; intro x; grind
  | succ k ih =>
    simp only [pathSum, matPowAct]
    let B' : Fin n → F := fun y => finSum n (fun z => J y z * (s z * s z) * B z)
    have hstep : dress s B' = matVec (symKernel J s) (dress s B) := by
      funext y
      simp only [dress, B', matVec, symKernel]
      rw [← finSum_mul_left]
      apply finSum_congr; intro z; grind
    have hcomm : ∀ m w, matPowAct (symKernel J s) m (matVec (symKernel J s) w) =
                        matVec (symKernel J s) (matPowAct (symKernel J s) m w) := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ j ihj => intro w; simp only [matPowAct, ihj w]
    rw [ih B', hstep, hcomm k (dress s B)]

/-- **Theorem 4 (`partition_eq_quadForm`)**: Exact partition function identity `Z_N = <b, K^N b>` for all `N >= 0`. -/
theorem partition_eq_quadForm {n : Nat} (J : Fin n → Fin n → F) (s : Fin n → F) (N : Nat) :
    pathSum J (fun x => s x * s x) N (constOne n) (constOne n) =
    inner s (matPowAct (symKernel J s) N s) := by
  have h := dressing_bridge_all_N J s N (constOne n) (constOne n)
  have hd : dress s (constOne n) = s := by
    funext x; simp only [dress, constOne]; grind
  rw [hd] at h; exact h

end LinearAlgebra

/-! ### Self-Contained Perron Simplicity & Strict Eigenvalue Separation -/

section PerronSelfContained

variable {F : Type} [OrdField F]

/-- **Theorem 5 (`perron_abs_eigval_le`)**: For any strictly positive kernel `K > 0` with
    Perron pair `(v, lam)` (`v > 0`, `K v = lam v`), every nonzero eigenvector `K u = mu u`
    satisfies `|mu| <= lam`. -/
theorem perron_abs_eigval_le {n : Nat} {K : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hKpos : ∀ x y, (0 : F) < K x y)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec K v = fun x => lam * v x)
    {u : Fin n → F} {μ : F}
    (hne : ∃ x, u x ≠ 0)
    (heig : matVec K u = fun x => μ * u x) :
    absF μ ≤ lam := by
  obtain ⟨x0, hx0⟩ := hne
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x0.val) x0.isLt
  obtain ⟨xm, hxm⟩ := fin_exists_max hn (fun x => absF (u x) / v x)
  let M : F := absF (u xm) / v xm
  have hMpos : (0 : F) < M := by
    have h0 : (0 : F) < absF (u x0) / v x0 :=
      div_pos_f (absF_pos_iff.mpr hx0) (hvpos x0)
    exact lt_of_lt_of_le_f h0 (hxm x0)
  have hbound : ∀ y, absF (u y) ≤ M * v y := fun y =>
    (div_le_iff_of_pos_f (hvpos y)).mp (hxm y)
  have hEq : absF μ * (M * v xm) = absF (matVec K u xm) := by
    have h1 := congrFun heig xm
    rw [h1, absF_mul]
    have hmv : M * v xm = absF (u xm) := by
      dsimp [M]
      have hne_v : v xm ≠ 0 := ne_of_gt_f (hvpos xm)
      grind
    rw [hmv]
  have hle1 : absF (matVec K u xm) ≤ finSum n (fun y => K xm y * absF (u y)) := by
    unfold matVec
    calc absF (finSum n (fun y => K xm y * u y))
        ≤ finSum n (fun y => absF (K xm y * u y)) := absF_finSum_le _
      _ = finSum n (fun y => K xm y * absF (u y)) := by
          apply finSum_congr; intro y
          rw [absF_mul, absF_of_nonneg (le_of_lt_f (hKpos xm y))]
  have hle2 : finSum n (fun y => K xm y * absF (u y)) ≤ lam * (M * v xm) := by
    calc finSum n (fun y => K xm y * absF (u y))
        ≤ finSum n (fun y => K xm y * (M * v y)) :=
          finSum_le (fun y => mul_le_mul_of_nonneg_left_f (hbound y) (le_of_lt_f (hKpos xm y)))
      _ = M * finSum n (fun y => K xm y * v y) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro y; grind
      _ = M * (lam * v xm) := by
          have := congrFun hPv xm; unfold matVec at this; rw [this]
      _ = lam * (M * v xm) := by grind
  have htot : absF μ * (M * v xm) ≤ lam * (M * v xm) := by
    rw [hEq]; exact le_trans_f hle1 hle2
  exact le_of_mul_le_mul_pos_right_f htot (OrdField.mul_pos hMpos (hvpos xm))

/-- Helper: If `|Σ f| = Σ |f|`, all `f i` share the same sign. -/
private theorem finSum_triangle_eq_same_sign {n : Nat} {f : Fin n → F}
    (heq : absF (finSum n f) = finSum n (fun i => absF (f i))) :
    (∀ i, (0 : F) ≤ f i) ∨ (∀ i, f i ≤ 0) := by
  have hcase : finSum n f = finSum n (fun i => absF (f i)) ∨
               -finSum n f = finSum n (fun i => absF (f i)) := by
    unfold absF at heq
    by_cases h : (0 : F) ≤ finSum n f
    · simp only [h, ↓reduceIte] at heq; exact Or.inl heq
    · simp only [h, ↓reduceIte] at heq; exact Or.inr heq
  rcases hcase with hpos | hneg
  · left
    have hdiff : finSum n (fun i => absF (f i) - f i) = 0 := by
      rw [finSum_sub, hpos]; grind
    have hall := finSum_eq_zero_of_nonneg (fun i => sub_nonneg_of_le_f (le_absF (f i))) hdiff
    intro i
    have hi : absF (f i) = f i := by have := hall i; grind
    rw [← hi]; exact absF_nonneg (f i)
  · right
    have hdiff : finSum n (fun i => absF (f i) + f i) = 0 := by
      rw [finSum_add, ← hneg]; grind
    have hnn : ∀ i, (0 : F) ≤ absF (f i) + f i := by
      intro i
      have h1 := neg_le_absF (f i)
      have h2 := add_le_add_right_f h1 (f i)
      have e : -f i + f i = (0 : F) := by grind
      rw [e] at h2; exact h2
    have hall := finSum_eq_zero_of_nonneg hnn hdiff
    intro i
    have hi : f i = -absF (f i) := by have := hall i; grind
    rw [hi]
    have h1 := neg_le_neg_f (absF_nonneg (f i))
    have e : -(0 : F) = 0 := by grind
    rw [e] at h1; exact h1

/-- **Theorem 6 (`perron_strict_and_simple`)**: Self-contained geometric simplicity and exclusion
    of `-lam`: for any strictly positive kernel `K > 0` with Perron pair `(v, lam)`, if a nonzero
    eigenvector `K u = mu u` satisfies `|mu| = lam`, then `mu = lam` AND `u = α v` for some `α ≠ 0`. -/
theorem perron_strict_and_simple {n : Nat} {K : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hKpos : ∀ x y, (0 : F) < K x y)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec K v = fun x => lam * v x)
    {u : Fin n → F} {μ : F}
    (hne : ∃ x, u x ≠ 0)
    (heig : matVec K u = fun x => μ * u x)
    (habs : absF μ = lam) :
    μ = lam ∧ ∃ α : F, α ≠ 0 ∧ ∀ x, u x = α * v x := by
  obtain ⟨x0, hx0⟩ := hne
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x0.val) x0.isLt
  obtain ⟨xm, hxm⟩ := fin_exists_max hn (fun x => absF (u x) / v x)
  let M : F := absF (u xm) / v xm
  have hMpos : (0 : F) < M :=
    lt_of_lt_of_le_f (div_pos_f (absF_pos_iff.mpr hx0) (hvpos x0)) (hxm x0)
  have hbound : ∀ y, absF (u y) ≤ M * v y := fun y =>
    (div_le_iff_of_pos_f (hvpos y)).mp (hxm y)
  have hmv : M * v xm = absF (u xm) := by
    dsimp [M]; have hne_v : v xm ≠ 0 := ne_of_gt_f (hvpos xm); grind
  have hEq : absF (matVec K u xm) = lam * (M * v xm) := by
    have h1 := congrFun heig xm
    rw [h1, absF_mul, habs, hmv]
  have hle1 : absF (matVec K u xm) ≤ finSum n (fun y => K xm y * absF (u y)) := by
    unfold matVec
    calc absF (finSum n (fun y => K xm y * u y))
        ≤ finSum n (fun y => absF (K xm y * u y)) := absF_finSum_le _
      _ = finSum n (fun y => K xm y * absF (u y)) := by
          apply finSum_congr; intro y
          rw [absF_mul, absF_of_nonneg (le_of_lt_f (hKpos xm y))]
  have htop : finSum n (fun y => K xm y * (M * v y)) = lam * (M * v xm) := by
    calc finSum n (fun y => K xm y * (M * v y))
        = M * finSum n (fun y => K xm y * v y) := by
            rw [← finSum_mul_left]; apply finSum_congr; intro y; grind
      _ = M * (lam * v xm) := by
            have := congrFun hPv xm; unfold matVec at this; rw [this]
      _ = lam * (M * v xm) := by grind
  have hle2 : finSum n (fun y => K xm y * absF (u y)) ≤ finSum n (fun y => K xm y * (M * v y)) :=
    finSum_le (fun y => mul_le_mul_of_nonneg_left_f (hbound y) (le_of_lt_f (hKpos xm y)))
  have heq2 : finSum n (fun y => K xm y * absF (u y)) = finSum n (fun y => K xm y * (M * v y)) :=
    le_antisymm_f hle2 (by rw [htop, ← hEq]; exact hle1)
  have heq1 : absF (finSum n (fun y => K xm y * u y)) =
              finSum n (fun y => absF (K xm y * u y)) := by
    have hr : finSum n (fun y => absF (K xm y * u y)) = finSum n (fun y => K xm y * absF (u y)) := by
      apply finSum_congr; intro y; rw [absF_mul, absF_of_nonneg (le_of_lt_f (hKpos xm y))]
    rw [hr, heq2, htop]
    exact hEq
  have habs_eq : ∀ y, absF (u y) = M * v y := by
    have hdiff : finSum n (fun y => K xm y * (M * v y - absF (u y))) = 0 := by
      have h1 : finSum n (fun y => K xm y * (M * v y - absF (u y))) =
                finSum n (fun y => K xm y * (M * v y)) - finSum n (fun y => K xm y * absF (u y)) := by
        rw [← finSum_sub]; apply finSum_congr; intro y; grind
      rw [h1, heq2]; grind
    have hall := finSum_eq_zero_of_nonneg
      (fun y => mul_nonneg_f (le_of_lt_f (hKpos xm y)) (sub_nonneg_of_le_f (hbound y))) hdiff
    intro y
    have hy := hall y
    have hneK : K xm y ≠ 0 := ne_of_gt_f (hKpos xm y)
    have hzero : M * v y - absF (u y) = 0 := by
      exact Classical.byContradiction fun hnz => by
        have h1 : K xm y * (M * v y - absF (u y)) ≠ 0 := by
          intro hmul
          have := congrArg (fun t => (K xm y)⁻¹ * t) hmul
          grind
        exact h1 hy
    grind
  have hsign := finSum_triangle_eq_same_sign heq1
  have hprop : ∃ α : F, α ≠ 0 ∧ ∀ y, u y = α * v y := by
    rcases hsign with hall_pos | hall_neg
    · refine ⟨M, ne_of_gt_f hMpos, fun y => ?_⟩
      have huy : (0 : F) ≤ u y := by
        have h1 := hall_pos y
        have h2 : (0 : F) * K xm y ≤ u y * K xm y := by
          have e0 : (0 : F) * K xm y = 0 := by grind
          have e1 : u y * K xm y = K xm y * u y := by grind
          rw [e0, e1]; exact h1
        exact le_of_mul_le_mul_pos_right_f h2 (hKpos xm y)
      rw [← absF_of_nonneg huy, habs_eq y]
    · refine ⟨-M, fun h => ne_of_gt_f hMpos (by grind), fun y => ?_⟩
      have huy : u y ≤ 0 := by
        have h1 := hall_neg y
        have h2 : u y * K xm y ≤ (0 : F) * K xm y := by
          have e0 : (0 : F) * K xm y = 0 := by grind
          have e1 : u y * K xm y = K xm y * u y := by grind
          rw [e0, e1]; exact h1
        exact le_of_mul_le_mul_pos_right_f h2 (hKpos xm y)
      have hn : absF (u y) = -u y := by
        rcases (OrdField.le_iff_lt_or_eq (u y) 0).mp huy with hlt | heq
        · exact absF_of_neg hlt
        · rw [heq, absF_zero]; grind
      have h2 := habs_eq y
      rw [hn] at h2; grind
  obtain ⟨α, hαne, hα⟩ := hprop
  have hmu_eq : μ = lam := by
    have h1 := congrFun heig x0
    have hu_fn : u = fun y => α * v y := funext hα
    rw [hu_fn, matVec_smul, hPv] at h1
    have hne_ax : α * v x0 ≠ 0 := by
      intro h0
      have hvne : v x0 ≠ 0 := ne_of_gt_f (hvpos x0)
      have : α = 0 := by
        have := congrArg (fun t => t * (v x0)⁻¹) h0
        grind
      exact hαne this
    have hdiff : (lam - μ) * (α * v x0) = 0 := by grind
    exact Classical.byContradiction fun hne_mu => by
      have : lam - μ ≠ 0 := by intro h; exact hne_mu (by grind)
      have := congrArg (fun t => (lam - μ)⁻¹ * t) hdiff
      have : α * v x0 = 0 := by grind
      exact hne_ax this
  exact ⟨hmu_eq, α, hαne, hα⟩

/-- **Theorem 7 (`perron_non_top_strict_lt`)**: Strict separation `|mu| < lam` for every
    nonzero eigenvector with eigenvalue `mu ≠ lam`. -/
theorem perron_non_top_strict_lt {n : Nat} {K : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hKpos : ∀ x y, (0 : F) < K x y)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec K v = fun x => lam * v x)
    {u : Fin n → F} {μ : F}
    (hne : ∃ x, u x ≠ 0)
    (heig : matVec K u = fun x => μ * u x)
    (hmu_ne : μ ≠ lam) :
    absF μ < lam := by
  have hle := perron_abs_eigval_le hKpos hvpos hPv hne heig
  rcases (OrdField.le_iff_lt_or_eq (absF μ) lam).mp hle with hlt | heq
  · exact hlt
  · have ⟨hmu, _⟩ := perron_strict_and_simple hKpos hvpos hPv hne heig heq
    exact False.elim (hmu_ne hmu)

/-- **Theorem 8 (`top_eigenmode_perp_zero`)**: Top-mode erasure — every eigenvector at `lam`
    is orthogonal to every fluctuation vector `u ⊥ v`. -/
theorem top_eigenmode_perp_zero {n : Nat} {K : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hKpos : ∀ x y, (0 : F) < K x y)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec K v = fun x => lam * v x)
    (hlam_pos : (0 : F) < lam)
    {e u : Fin n → F}
    (heig : matVec K e = fun x => lam * e x)
    (hperp : inner v u = 0) :
    inner e u = 0 := by
  by_cases he0 : ∀ x, e x = 0
  · unfold inner
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_zero n
    · intro i; rw [he0 i]; grind
  · have hne : ∃ x, e x ≠ 0 :=
      Classical.byContradiction fun h => by
        apply he0; intro x
        exact Classical.byContradiction fun hnx => h ⟨x, hnx⟩
    have habs : absF lam = lam := absF_of_nonneg (le_of_lt_f hlam_pos)
    obtain ⟨_, α, _, hα⟩ := perron_strict_and_simple hKpos hvpos hPv hne heig habs
    have hef : e = fun x => α * v x := funext hα
    rw [hef, inner_smul_left, hperp]; grind

/-- **Theorem 9 (`non_top_eigenmode_perp_perron`)**: Every eigenvector of a symmetric kernel `K`
    with eigenvalue `mu ≠ lam` is orthogonal to the Perron vector `v`. -/
theorem non_top_eigenmode_perp_perron {n : Nat} {K : Fin n → Fin n → F} {v e : Fin n → F} {lam μ : F}
    (hsym : ∀ x y, K x y = K y x)
    (hPv : matVec K v = fun x => lam * v x)
    (heig : matVec K e = fun x => μ * e x)
    (hne : μ ≠ lam) :
    inner v e = 0 := by
  have h1 := matVec_symm hsym v e
  rw [hPv, heig, inner_smul_left, inner_smul_right] at h1
  have hdiff : (μ - lam) * inner v e = 0 := by grind
  have hne' : μ - lam ≠ 0 := fun h => hne (by grind)
  have := congrArg (fun t => (μ - lam)⁻¹ * t) hdiff
  grind

/-- **Theorem 10 (`perp_invariant_eigen` / `perp_invariant_pow`)**: Invariance of the fluctuation
    sector `v^⊥` under an unnormalized symmetric kernel `K` with `K v = lam v`. -/
theorem perp_invariant_eigen {n : Nat} {K : Fin n → Fin n → F} {v u : Fin n → F} {lam : F}
    (hsym : ∀ x y, K x y = K y x)
    (hPv : matVec K v = fun x => lam * v x)
    (hperp : inner v u = 0) :
    inner v (matVec K u) = 0 := by
  rw [matVec_symm hsym, hPv, inner_smul_left, hperp]; grind

theorem perp_invariant_pow {n : Nat} {K : Fin n → Fin n → F} {v u : Fin n → F} {lam : F}
    (hsym : ∀ x y, K x y = K y x)
    (hPv : matVec K v = fun x => lam * v x)
    (hperp : inner v u = 0) :
    ∀ N : Nat, inner v (matPowAct K N u) = 0
  | 0 => hperp
  | N + 1 => perp_invariant_eigen hsym hPv (perp_invariant_pow hsym hPv hperp N)

theorem perron_eigval_pos {n : Nat} (hn : 0 < n) {K : Fin n → Fin n → F} {v : Fin n → F} {lam : F}
    (hKpos : ∀ x y, (0 : F) < K x y)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec K v = fun x => lam * v x) :
    (0 : F) < lam := by
  let x0 : Fin n := ⟨0, hn⟩
  have h1 := congrFun hPv x0
  have hsum : (0 : F) < matVec K v x0 :=
    finSum_pos_of_nonneg_exists_pos
      (fun y => le_of_lt_f (OrdField.mul_pos (hKpos x0 y) (hvpos y)))
      x0 (OrdField.mul_pos (hKpos x0 x0) (hvpos x0))
  rw [h1] at hsum
  have hmul : (0 : F) * v x0 < lam * v x0 := by
    have e : (0 : F) * v x0 = 0 := by grind
    rw [e]; exact hsum
  exact lt_of_mul_lt_mul_pos_right_f hmul (hvpos x0)

end PerronSelfContained

/-! ### Orthogonal Spectral Decomposition, Operator Modulus, Sharpness, and Correlation Decay -/

section SpectralModulus

variable {F : Type} [OrdField F]

/-- Square-root-free orthogonal spectral decomposition of a finite-dimensional symmetric
    strictly positive kernel `K` over an ordered field `F`. -/
structure OrthogonalSpectralData (n : Nat) (K : Fin n → Fin n → F) where
  n_pos : 0 < n
  K_pos : ∀ x y, (0 : F) < K x y
  K_symm : ∀ x y, K x y = K y x
  v : Fin n → F
  lam : F
  v_pos : ∀ x, (0 : F) < v x
  Perron_eq : matVec K v = fun x => lam * v x
  evals : Fin n → F
  evecs : Fin n → Fin n → F
  evecs_normSq_pos : ∀ j, (0 : F) < normSq (evecs j)
  evecs_eigen : ∀ j, matVec K (evecs j) = fun x => evals j * evecs j x
  parseval_normSq : ∀ u : Fin n → F,
    normSq u = finSum n (fun j => (inner (evecs j) u * inner (evecs j) u) / normSq (evecs j))
  spectral_bilin : ∀ (N : Nat) (u w : Fin n → F),
    inner u (matPowAct K N w) =
      finSum n (fun j => (evals j ^ N) * (inner (evecs j) u * inner (evecs j) w) / normSq (evecs j))

namespace OrthogonalSpectralData

variable {n : Nat} {K : Fin n → Fin n → F} (S : OrthogonalSpectralData n K)

theorem lam_pos : (0 : F) < S.lam :=
  perron_eigval_pos S.n_pos S.K_pos S.v_pos S.Perron_eq

theorem v_normSq_pos : (0 : F) < normSq S.v :=
  normSq_pos_of_exists_ne_zero ⟨0, S.n_pos⟩ (ne_of_gt_f (S.v_pos ⟨0, S.n_pos⟩))

theorem evec_exists_ne_zero (j : Fin n) : ∃ x, S.evecs j x ≠ 0 :=
  Classical.byContradiction fun h => by
    have hall : ∀ x, S.evecs j x = 0 := fun x =>
      Classical.byContradiction fun hnx => h ⟨x, hnx⟩
    have hz := (normSq_eq_zero_iff (S.evecs j)).mpr hall
    exact ne_of_gt_f (S.evecs_normSq_pos j) hz

/-- Non-Perron spectral weight at eigenindex `j`: `0` if `mu_j = lam`, else `|mu_j|`. -/
noncomputable def nonTopAbs (j : Fin n) : F :=
  if S.evals j = S.lam then 0 else absF (S.evals j)

/-- **Definition (`specGap`)**: Exact fluctuation-sector operator modulus. -/
noncomputable def specGap : F :=
  finMax n S.nonTopAbs

/-- **Definition (`specRatio`)**: Relative contraction rate `specGap / lam`. -/
noncomputable def specRatio : F :=
  S.specGap / S.lam

theorem nonTopAbs_nonneg (j : Fin n) : (0 : F) ≤ S.nonTopAbs j := by
  unfold nonTopAbs
  by_cases h : S.evals j = S.lam
  · simp only [h, ↓reduceIte]; exact le_refl_f 0
  · simp only [h, ↓reduceIte]; exact absF_nonneg _

theorem nonTopAbs_lt_lam (j : Fin n) : S.nonTopAbs j < S.lam := by
  unfold nonTopAbs
  by_cases h : S.evals j = S.lam
  · simp only [h, ↓reduceIte]; exact S.lam_pos
  · simp only [h, ↓reduceIte]
    exact perron_non_top_strict_lt S.K_pos S.v_pos S.Perron_eq
      (S.evec_exists_ne_zero j) (S.evecs_eigen j) h

/-- **Theorem 11 (`specGap_nonneg` & `specGap_lt_perron` & `specRatio_lt_one`)**:
    `0 <= specGap < lam` and `0 <= specRatio < 1`. -/
theorem specGap_nonneg : (0 : F) ≤ S.specGap :=
  le_trans_f (S.nonTopAbs_nonneg ⟨0, S.n_pos⟩) (le_finMax S.nonTopAbs ⟨0, S.n_pos⟩)

theorem specGap_lt_perron : S.specGap < S.lam :=
  finMax_lt S.n_pos S.nonTopAbs_lt_lam

theorem specRatio_nonneg : (0 : F) ≤ S.specRatio :=
  div_nonneg_f S.specGap_nonneg S.lam_pos

theorem specRatio_lt_one : S.specRatio < 1 := by
  unfold specRatio
  have h := div_lt_div_of_pos_f S.specGap_lt_perron S.lam_pos
  have hne : S.lam ≠ 0 := ne_of_gt_f S.lam_pos
  have e : S.lam / S.lam = 1 := by grind
  rw [e] at h; exact h

theorem spectral_normSq_pow (N : Nat) (u : Fin n → F) :
    normSq (matPowAct K N u) =
    finSum n (fun j => (S.evals j ^ (2 * N)) * (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j)) := by
  rw [S.parseval_normSq (matPowAct K N u)]
  apply finSum_congr; intro j
  have hcoord : inner (S.evecs j) (matPowAct K N u) = S.evals j ^ N * inner (S.evecs j) u := by
    rw [matPowAct_symm S.K_symm N, matPowAct_eigen (S.evecs_eigen j) N, inner_smul_left]
  rw [hcoord, pow_two_mul_f]
  have hp : (S.evals j ^ N) * (S.evals j ^ N) = (S.evals j * S.evals j) ^ N := by
    clear hcoord
    induction N with
    | zero => grind
    | succ k ih =>
      have e1 : S.evals j ^ (k + 1) = S.evals j ^ k * S.evals j := by grind
      have e2 : (S.evals j * S.evals j) ^ (k + 1) = (S.evals j * S.evals j) ^ k * (S.evals j * S.evals j) := by grind
      rw [e1, e2, ← ih]; grind
  rw [← hp]; grind

/-- **Theorem 12 (`normSq_iter_le_specGap`)**: Exact fluctuation-sector power-law operator bound
    `||K^N u||^2 <= specGap^(2N) * ||u||^2` for every `u ⊥ v` and every `N >= 0`. -/
theorem normSq_iter_le_specGap (N : Nat) {u : Fin n → F} (hperp : inner S.v u = 0) :
    normSq (matPowAct K N u) ≤ (S.specGap ^ (2 * N)) * normSq u := by
  rw [S.spectral_normSq_pow N u, S.parseval_normSq u, ← finSum_mul_left]
  apply finSum_le; intro j
  by_cases htop : S.evals j = S.lam
  · have hz : inner (S.evecs j) u = 0 :=
      top_eigenmode_perp_zero S.K_pos S.v_pos S.Perron_eq S.lam_pos
        (by rw [← htop]; exact S.evecs_eigen j) hperp
    rw [hz]
    have e1 : S.evals j ^ (2 * N) * ((0 : F) * 0) / normSq (S.evecs j) = 0 := by grind
    have e2 : S.specGap ^ (2 * N) * (((0 : F) * 0) / normSq (S.evecs j)) = 0 := by grind
    rw [e1, e2]; exact le_refl_f 0
  · have hle_abs : absF (S.evals j) ≤ S.specGap := by
      have h1 := le_finMax S.nonTopAbs j
      unfold nonTopAbs at h1
      simp only [htop, ↓reduceIte] at h1; exact h1
    have hsq_le : S.evals j * S.evals j ≤ S.specGap * S.specGap := by
      rw [← absF_sq (S.evals j)]
      exact mul_le_mul_f hle_abs hle_abs (absF_nonneg _) S.specGap_nonneg
    have hpow : S.evals j ^ (2 * N) ≤ S.specGap ^ (2 * N) := by
      rw [pow_two_mul_f, pow_two_mul_f]
      exact pow_le_pow_f (sq_nonneg_f _) hsq_le N
    have hc_nn : (0 : F) ≤ (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j) :=
      div_nonneg_f (sq_nonneg_f _) (S.evecs_normSq_pos j)
    have hmul := mul_le_mul_of_nonneg_right_f hpow hc_nn
    have e : S.evals j ^ (2 * N) * (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j) =
             S.evals j ^ (2 * N) * ((inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j)) := by grind
    rw [e]; exact hmul

/-- **Theorem 13 (`normSq_act_le_specGap`)**: Single-step fluctuation-sector operator bound
    `||K u||^2 <= specGap^2 * ||u||^2`. -/
theorem normSq_act_le_specGap {u : Fin n → F} (hperp : inner S.v u = 0) :
    normSq (matVec K u) ≤ (S.specGap * S.specGap) * normSq u := by
  have h := S.normSq_iter_le_specGap 1 hperp
  change normSq (matVec K u) ≤ (S.specGap ^ (2 * 1)) * normSq u at h
  have e : S.specGap ^ (2 * 1) = S.specGap * S.specGap := by grind
  rw [e] at h; exact h

/-- **Theorem 14 (`bilin_iter_bound_sq`)**: Exact Cauchy-Schwarz fluctuation-sector bilinear bound
    `<u, K^N w>^2 <= specGap^(2N) * ||u||^2 * ||w||^2` whenever `u ⊥ v` (for ARBITRARY `w`). -/
theorem bilin_iter_bound_sq (N : Nat) {u : Fin n → F} (hperp : inner S.v u = 0) (w : Fin n → F) :
    inner u (matPowAct K N w) * inner u (matPowAct K N w) ≤
    (S.specGap ^ (2 * N)) * normSq u * normSq w := by
  rw [matPowAct_symm S.K_symm N]
  have h1 := cauchy_schwarz_sq (matPowAct K N u) w
  have h2 := mul_le_mul_of_nonneg_right_f (S.normSq_iter_le_specGap N hperp) (normSq_nonneg w)
  have e : (S.specGap ^ (2 * N) * normSq u) * normSq w = S.specGap ^ (2 * N) * normSq u * normSq w := by grind
  rw [e] at h2
  exact le_trans_f h1 h2

/-- **Theorem 15 (`quadForm_fluct_abs_le`)**: Direct linear (non-squared) fluctuation quadratic-form
    bound `|<u, K^N u>| <= specGap^N * ||u||^2` for all `u ⊥ v` and all `N >= 0`. -/
theorem quadForm_fluct_abs_le (N : Nat) {u : Fin n → F} (hperp : inner S.v u = 0) :
    absF (inner u (matPowAct K N u)) ≤ (S.specGap ^ N) * normSq u := by
  rw [S.spectral_bilin N u u, S.parseval_normSq u, ← finSum_mul_left]
  refine le_trans_f (absF_finSum_le _) ?_
  apply finSum_le; intro j
  by_cases htop : S.evals j = S.lam
  · have hz : inner (S.evecs j) u = 0 :=
      top_eigenmode_perp_zero S.K_pos S.v_pos S.Perron_eq S.lam_pos
        (by rw [← htop]; exact S.evecs_eigen j) hperp
    rw [hz]
    have e1 : S.evals j ^ N * ((0 : F) * 0) / normSq (S.evecs j) = 0 := by grind
    have e2 : S.specGap ^ N * (((0 : F) * 0) / normSq (S.evecs j)) = 0 := by grind
    rw [e1, e2, absF_zero]; exact le_refl_f 0
  · have hle_abs : absF (S.evals j) ≤ S.specGap := by
      have h1 := le_finMax S.nonTopAbs j
      unfold nonTopAbs at h1; simp only [htop, ↓reduceIte] at h1; exact h1
    have hpow : absF (S.evals j ^ N) ≤ S.specGap ^ N := by
      rw [absF_pow]
      exact pow_le_pow_f (absF_nonneg _) hle_abs N
    have hc_nn : (0 : F) ≤ (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j) :=
      div_nonneg_f (sq_nonneg_f _) (S.evecs_normSq_pos j)
    have heq : absF (S.evals j ^ N * (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j)) =
               absF (S.evals j ^ N) * ((inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j)) := by
      have e : S.evals j ^ N * (inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j) =
               S.evals j ^ N * ((inner (S.evecs j) u * inner (S.evecs j) u) / normSq (S.evecs j)) := by grind
      rw [e, absF_mul, absF_of_nonneg hc_nn]
    rw [heq]
    exact mul_le_mul_of_nonneg_right_f hpow hc_nn

/-- **Theorem 16 (`exists_attaining_fluctuation`)**: Complete sharpness dichotomy for `n >= 2`:
    splitting at `specGap > 0` (non-Perron eigenmode) vs. `specGap = 0` (explicit 2-point vector
    `v(1) δ_0 - v(0) δ_1`). -/
theorem exists_attaining_fluctuation (hn2 : 2 ≤ n) :
    ∃ u : Fin n → F, inner S.v u = 0 ∧ (0 : F) < normSq u ∧
      normSq (matVec K u) = (S.specGap * S.specGap) * normSq u := by
  rcases (OrdField.le_iff_lt_or_eq 0 S.specGap).mp S.specGap_nonneg with hpos | hzero
  · obtain ⟨j0, hj0⟩ := finMax_attained S.n_pos S.nonTopAbs
    have hnot_top : S.evals j0 ≠ S.lam := by
      intro heq
      unfold nonTopAbs at hj0
      simp only [heq, ↓reduceIte] at hj0
      change S.specGap = 0 at hj0
      rw [hj0] at hpos
      exact OrdField.lt_irrefl 0 hpos
    have hgap_eq : S.specGap = absF (S.evals j0) := by
      change finMax n S.nonTopAbs = absF (S.evals j0)
      rw [hj0]; unfold nonTopAbs; simp only [hnot_top, ↓reduceIte]
    refine ⟨S.evecs j0,
      non_top_eigenmode_perp_perron S.K_symm S.Perron_eq (S.evecs_eigen j0) hnot_top,
      S.evecs_normSq_pos j0, ?_⟩
    rw [S.evecs_eigen j0, normSq_smul, hgap_eq, absF_sq]
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let u : Fin n → F := fun i =>
      if i = i0 then S.v i1 else if i = i1 then -S.v i0 else 0
    have hperp : inner S.v u = 0 := by
      unfold inner u
      have hc : finSum n (fun i => S.v i * (if i = i0 then S.v i1 else if i = i1 then -S.v i0 else 0)) =
                finSum n (fun i => (if i = i0 then S.v i0 * S.v i1 else 0) +
                                   (if i = i1 then -(S.v i1 * S.v i0) else 0)) := by
        apply finSum_congr; intro i
        by_cases h0 : i = i0
        · subst h0; simp only [↓reduceIte, h01]; grind
        · by_cases h1 : i = i1
          · subst h1; simp only [h0, ↓reduceIte]; grind
          · simp only [h0, h1, ↓reduceIte]; grind
      rw [hc, finSum_add, finSum_single, finSum_single]; grind
    have hunz : u i0 ≠ 0 := by
      have hu0 : u i0 = S.v i1 := by simp [u]
      rw [hu0]; exact ne_of_gt_f (S.v_pos i1)
    have hnorm : (0 : F) < normSq u := normSq_pos_of_exists_ne_zero i0 hunz
    have hle := S.normSq_act_le_specGap hperp
    rw [← hzero] at hle
    have hz_rhs : ((0 : F) * 0) * normSq u = 0 := by grind
    rw [hz_rhs] at hle
    have heq0 : normSq (matVec K u) = 0 := le_antisymm_f hle (normSq_nonneg _)
    refine ⟨u, hperp, hnorm, ?_⟩
    rw [heq0, ← hzero]; grind

/-- **Theorem 17 (`specGap_sq_isGreatest`)**: For `n >= 2`, `specGap^2` is the exact greatest
    element of the set of squared norm ratios `{||K u||^2 / ||u||^2 : u ⊥ v, ||u||^2 > 0}`. -/
theorem specGap_sq_isGreatest (hn2 : 2 ≤ n) :
    (∃ u : Fin n → F, inner S.v u = 0 ∧ (0 : F) < normSq u ∧
      normSq (matVec K u) / normSq u = S.specGap * S.specGap) ∧
    (∀ u : Fin n → F, inner S.v u = 0 → (0 : F) < normSq u →
      normSq (matVec K u) / normSq u ≤ S.specGap * S.specGap) := by
  constructor
  · obtain ⟨u, hperp, hpos, heq⟩ := S.exists_attaining_fluctuation hn2
    refine ⟨u, hperp, hpos, ?_⟩
    rw [heq]
    have hne : normSq u ≠ 0 := ne_of_gt_f hpos
    grind
  · intro u hperp hpos
    exact (div_le_iff_of_pos_f hpos).mpr (S.normSq_act_le_specGap hperp)

/-! #### Partition Function Split, Constructive Algebraic Threshold, PSD Strengthening, Connected Decay -/

/-- Squared Perron overlap `c^2 = <v, b>^2 / ||v||^2` of a positive dressed constant `b`. -/
def perronOverlapSq (b : Fin n → F) : F :=
  (inner S.v b * inner S.v b) / normSq S.v

/-- Fluctuation component `u_b = b - (<v, b>/||v||^2) v` of `b`. -/
def fluctPart (b : Fin n → F) : Fin n → F :=
  fun i => b i - (inner S.v b / normSq S.v) * S.v i

theorem fluctPart_perp (b : Fin n → F) : inner S.v (S.fluctPart b) = 0 := by
  unfold fluctPart
  rw [inner_sub_right, inner_smul_right]
  have hne : normSq S.v ≠ 0 := ne_of_gt_f S.v_normSq_pos
  change inner S.v b - inner S.v b / normSq S.v * normSq S.v = 0
  grind

theorem perronOverlapSq_pos {b : Fin n → F} (hb : ∀ x, (0 : F) < b x) :
    (0 : F) < S.perronOverlapSq b := by
  unfold perronOverlapSq
  have hin : (0 : F) < inner S.v b :=
    finSum_pos_of_nonneg_exists_pos
      (fun x => le_of_lt_f (OrdField.mul_pos (S.v_pos x) (hb x)))
      ⟨0, S.n_pos⟩ (OrdField.mul_pos (S.v_pos ⟨0, S.n_pos⟩) (hb ⟨0, S.n_pos⟩))
  exact div_pos_f (OrdField.mul_pos hin hin) S.v_normSq_pos

theorem pythagorean_split (b : Fin n → F) :
    normSq b = S.perronOverlapSq b + normSq (S.fluctPart b) := by
  let α := inner S.v b / normSq S.v
  have hre : b = fun i => α * S.v i + S.fluctPart b i := by
    funext i; simp only [fluctPart, α]; grind
  have hperp := S.fluctPart_perp b
  calc normSq b
      = inner (fun i => α * S.v i + S.fluctPart b i) (fun i => α * S.v i + S.fluctPart b i) := by
          unfold normSq; rw [← hre]
    _ = (α * α) * normSq S.v + normSq (S.fluctPart b) := by
          rw [inner_add_left, inner_add_right, inner_add_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              inner_comm (S.fluctPart b) S.v, hperp]
          unfold normSq; grind
    _ = S.perronOverlapSq b + normSq (S.fluctPart b) := by
          unfold perronOverlapSq; dsimp [α]
          have hne : normSq S.v ≠ 0 := ne_of_gt_f S.v_normSq_pos
          grind

/-- **Theorem 18 (`quadForm_split`)**: Exact symmetric quadratic-form split for all `N >= 0`
    (no eigenbasis index identification needed). -/
theorem quadForm_split (N : Nat) (b : Fin n → F) :
    inner b (matPowAct K N b) =
    S.perronOverlapSq b * (S.lam ^ N) + inner (S.fluctPart b) (matPowAct K N (S.fluctPart b)) := by
  let α := inner S.v b / normSq S.v
  let u := S.fluctPart b
  have hb : b = fun i => α * S.v i + u i := by
    funext i; simp only [u, fluctPart, α]; grind
  have hperp : inner S.v u = 0 := S.fluctPart_perp b
  have hKu_perp : inner S.v (matPowAct K N u) = 0 :=
    perp_invariant_pow S.K_symm S.Perron_eq hperp N
  have hKv : matPowAct K N S.v = fun i => S.lam ^ N * S.v i :=
    matPowAct_eigen S.Perron_eq N
  calc inner b (matPowAct K N b)
      = inner (fun i => α * S.v i + u i) (matPowAct K N (fun i => α * S.v i + u i)) := by rw [← hb]
    _ = inner (fun i => α * S.v i + u i)
          (fun i => α * (S.lam ^ N * S.v i) + matPowAct K N u i) := by
          rw [matPowAct_add, matPowAct_smul, hKv]
    _ = α * (α * (S.lam ^ N * normSq S.v)) + inner u (matPowAct K N u) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
          rw [inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
              inner_smul_right, inner_smul_right]
          rw [hKu_perp, inner_comm u S.v, hperp]
          unfold normSq; grind
    _ = S.perronOverlapSq b * (S.lam ^ N) + inner u (matPowAct K N u) := by
          unfold perronOverlapSq; dsimp [α]
          have hne : normSq S.v ≠ 0 := ne_of_gt_f S.v_normSq_pos
          grind

/-- **Theorem 19 (`partition_two_sided_bound`)**: Exact two-sided partition-function enclosure for all `N >= 0`. -/
theorem partition_two_sided_bound (N : Nat) (b : Fin n → F) :
    S.perronOverlapSq b * (S.lam ^ N) - (S.specGap ^ N) * normSq (S.fluctPart b) ≤
      inner b (matPowAct K N b) ∧
    inner b (matPowAct K N b) ≤
      S.perronOverlapSq b * (S.lam ^ N) + (S.specGap ^ N) * normSq (S.fluctPart b) := by
  rw [S.quadForm_split N b]
  have habs := S.quadForm_fluct_abs_le N (S.fluctPart_perp b)
  rcases absF_le_iff.mp habs with ⟨hlo, hhi⟩
  constructor
  · have := add_le_add_left_f hlo (S.perronOverlapSq b * S.lam ^ N)
    have e : S.perronOverlapSq b * S.lam ^ N + -(S.specGap ^ N * normSq (S.fluctPart b)) =
             S.perronOverlapSq b * S.lam ^ N - S.specGap ^ N * normSq (S.fluctPart b) := by grind
    rw [e] at this; exact this
  · exact add_le_add_left_f hhi (S.perronOverlapSq b * S.lam ^ N)

/-- **Theorem 20 (`bernoulli_pow_le`)**: Elementary Bernoulli decay inequality `r^N * (1 + N*(1 - r)) <= 1`
    for all `0 <= r <= 1` and all `N : Nat`. -/
theorem bernoulli_pow_le {r : F} (hr0 : (0 : F) ≤ r) (hr1 : r ≤ 1) :
    ∀ N : Nat, (r ^ N) * (1 + natF N * (1 - r)) ≤ 1
  | 0 => by
    simp only [natF]
    have e : r ^ 0 * (1 + (0 : F) * (1 - r)) = 1 := by grind
    rw [e]; exact le_refl_f 1
  | N + 1 => by
    have ih := bernoulli_pow_le hr0 hr1 N
    have hstep : r * (1 + natF (N + 1) * (1 - r)) ≤ 1 + natF N * (1 - r) := by
      apply le_of_sub_nonneg_f
      simp only [natF]
      have e : (1 + natF N * (1 - r)) - r * (1 + (natF N + 1) * (1 - r)) =
               (1 - r) * (1 - r) * (natF N + 1) := by grind
      rw [e]
      exact mul_nonneg_f (sq_nonneg_f (1 - r)) (add_nonneg_f (natF_nonneg N) (le_of_lt_f OrdField.zero_lt_one))
    have hmul := mul_le_mul_of_nonneg_left_f hstep (pow_nonneg_f hr0 N)
    have e : r ^ (N + 1) * (1 + natF (N + 1) * (1 - r)) =
             r ^ N * (r * (1 + natF (N + 1) * (1 - r))) := by grind
    rw [e]
    exact le_trans_f hmul ih

/-- **Theorem 21 (`explicit_algebraic_threshold_works`)**: Constructive, observable-independent
    algebraic threshold: whenever `N * c^2 * (1 - specRatio) >= 2 * ||u_b||^2`, we have
    `Z_N >= (1/2) * c^2 * lam^N > 0`. -/
theorem explicit_algebraic_threshold_works {b : Fin n → F} (hb : ∀ x, (0 : F) < b x)
    {N : Nat}
    (hN : 2 * normSq (S.fluctPart b) ≤ natF N * S.perronOverlapSq b * (1 - S.specRatio)) :
    (S.perronOverlapSq b * (S.lam ^ N)) / 2 ≤ inner b (matPowAct K N b) := by
  have hc : (0 : F) < S.perronOverlapSq b := S.perronOverlapSq_pos hb
  have hbern := bernoulli_pow_le S.specRatio_nonneg (le_of_lt_f S.specRatio_lt_one) N
  have hfluct : (S.specRatio ^ N) * normSq (S.fluctPart b) ≤ S.perronOverlapSq b / 2 := by
    have hstep1 : 2 * normSq (S.fluctPart b) ≤ S.perronOverlapSq b * (1 + natF N * (1 - S.specRatio)) := by
      have h0 : (0 : F) ≤ S.perronOverlapSq b := le_of_lt_f hc
      have hadd := add_le_add_left_f hN (S.perronOverlapSq b)
      have e : S.perronOverlapSq b + natF N * S.perronOverlapSq b * (1 - S.specRatio) =
               S.perronOverlapSq b * (1 + natF N * (1 - S.specRatio)) := by grind
      rw [e] at hadd
      have h0' : 2 * normSq (S.fluctPart b) ≤ S.perronOverlapSq b + 2 * normSq (S.fluctPart b) := by
        have h := add_le_add_right_f h0 (2 * normSq (S.fluctPart b))
        have e0 : (0 : F) + 2 * normSq (S.fluctPart b) = 2 * normSq (S.fluctPart b) := by grind
        rw [e0] at h; exact h
      exact le_trans_f h0' hadd
    have hstep2 := mul_le_mul_of_nonneg_left_f hstep1 (pow_nonneg_f S.specRatio_nonneg N)
    have hstep3 : S.specRatio ^ N * (S.perronOverlapSq b * (1 + natF N * (1 - S.specRatio))) ≤
                  S.perronOverlapSq b := by
      have e : S.specRatio ^ N * (S.perronOverlapSq b * (1 + natF N * (1 - S.specRatio))) =
               S.perronOverlapSq b * (S.specRatio ^ N * (1 + natF N * (1 - S.specRatio))) := by grind
      rw [e]
      have hm := mul_le_mul_of_nonneg_left_f hbern (le_of_lt_f hc)
      have e1 : S.perronOverlapSq b * 1 = S.perronOverlapSq b := by grind
      rw [e1] at hm; exact hm
    have htot := le_trans_f hstep2 hstep3
    have hdiv := div_le_div_of_pos_f htot two_pos_f
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    have e : S.specRatio ^ N * (2 * normSq (S.fluctPart b)) / 2 =
             S.specRatio ^ N * normSq (S.fluctPart b) := by grind
    rw [e] at hdiv; exact hdiv
  have hlamN_pos : (0 : F) < S.lam ^ N := pow_pos_f S.lam_pos N
  have hscale := mul_le_mul_of_nonneg_right_f hfluct (le_of_lt_f hlamN_pos)
  have hgap_eq : (S.specRatio ^ N) * normSq (S.fluctPart b) * (S.lam ^ N) =
                 (S.specGap ^ N) * normSq (S.fluctPart b) := by
    unfold specRatio
    rw [pow_div_f S.specGap (ne_of_gt_f S.lam_pos) N]
    have hne : S.lam ^ N ≠ 0 := ne_of_gt_f hlamN_pos
    grind
  rw [hgap_eq] at hscale
  have hlo := (S.partition_two_sided_bound N b).1
  have hsub : (S.perronOverlapSq b * (S.lam ^ N)) / 2 ≤
              S.perronOverlapSq b * (S.lam ^ N) - (S.specGap ^ N) * normSq (S.fluctPart b) := by
    apply le_of_sub_nonneg_f
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    have e : (S.perronOverlapSq b * S.lam ^ N - S.specGap ^ N * normSq (S.fluctPart b)) -
             (S.perronOverlapSq b * S.lam ^ N) / 2 =
             (S.perronOverlapSq b / 2) * S.lam ^ N - S.specGap ^ N * normSq (S.fluctPart b) := by grind
    rw [e]; exact sub_nonneg_of_le_f hscale
  exact le_trans_f hsub hlo

/-- **Theorem 22 (`gibbsCorr_decay_uniform_threshold`)**: Fixed-extent normalized two-point decay
    past the explicit observable-independent algebraic threshold (zero `+1` ambiguity). -/
theorem gibbsCorr_decay_uniform_threshold {b : Fin n → F} (hb : ∀ x, (0 : F) < b x)
    {N : Nat}
    (hN : 2 * normSq (S.fluctPart b) ≤ natF N * S.perronOverlapSq b * (1 - S.specRatio))
    {a1 a2 : Fin n → F} (hperp1 : inner S.v a1 = 0) :
    (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) *
      (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) ≤
    (4 * normSq a1 * normSq a2 / (S.perronOverlapSq b * S.perronOverlapSq b)) *
      (S.specRatio ^ (2 * N)) := by
  have hc : (0 : F) < S.perronOverlapSq b := S.perronOverlapSq_pos hb
  have hlamN : (0 : F) < S.lam ^ N := pow_pos_f S.lam_pos N
  have hZlo : (S.perronOverlapSq b * S.lam ^ N) / 2 ≤ inner b (matPowAct K N b) :=
    S.explicit_algebraic_threshold_works hb hN
  have hZpos : (0 : F) < inner b (matPowAct K N b) :=
    lt_of_lt_of_le_f (div_pos_f (OrdField.mul_pos hc hlamN) two_pos_f) hZlo
  have hZsq : ((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2) ≤
              inner b (matPowAct K N b) * inner b (matPowAct K N b) :=
    mul_le_mul_f hZlo hZlo (le_of_lt_f (div_pos_f (OrdField.mul_pos hc hlamN) two_pos_f)) (le_of_lt_f hZpos)
  have hnum := S.bilin_iter_bound_sq N hperp1 a2
  have hnum_nn : (0 : F) ≤ S.specGap ^ (2 * N) * normSq a1 * normSq a2 :=
    mul_nonneg_f (mul_nonneg_f (pow_nonneg_f S.specGap_nonneg (2 * N)) (normSq_nonneg a1)) (normSq_nonneg a2)
  have hden_pos : (0 : F) < ((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2) :=
    sq_pos_of_ne_zero_f (ne_of_gt_f (div_pos_f (OrdField.mul_pos hc hlamN) two_pos_f))
  have h1 : inner a1 (matPowAct K N a2) * inner a1 (matPowAct K N a2) /
              (inner b (matPowAct K N b) * inner b (matPowAct K N b)) ≤
            (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
              (((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2)) := by
    have hstep1 := div_le_div_of_pos_f hnum (sq_pos_of_ne_zero_f (ne_of_gt_f hZpos))
    have hstep2 : (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                    (inner b (matPowAct K N b) * inner b (matPowAct K N b)) ≤
                  (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                    (((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2)) := by
      have hZsq_pos := sq_pos_of_ne_zero_f (ne_of_gt_f hZpos)
      rw [div_le_iff_of_pos_f hZsq_pos]
      have h2 := mul_le_mul_of_nonneg_left_f hZsq (div_nonneg_f hnum_nn hden_pos)
      have hne_d : ((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2) ≠ 0 :=
        ne_of_gt_f hden_pos
      have e : S.specGap ^ (2 * N) * normSq a1 * normSq a2 /
                (((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2)) *
                (((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2)) =
               S.specGap ^ (2 * N) * normSq a1 * normSq a2 := by grind
      rw [e] at h2; exact h2
    exact le_trans_f hstep1 hstep2
  have hlhs : (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) *
                (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) =
              inner a1 (matPowAct K N a2) * inner a1 (matPowAct K N a2) /
                (inner b (matPowAct K N b) * inner b (matPowAct K N b)) := by
    have hne : inner b (matPowAct K N b) ≠ 0 := ne_of_gt_f hZpos
    grind
  have hrhs : (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                (((S.perronOverlapSq b * S.lam ^ N) / 2) * ((S.perronOverlapSq b * S.lam ^ N) / 2)) =
              (4 * normSq a1 * normSq a2 / (S.perronOverlapSq b * S.perronOverlapSq b)) *
                (S.specRatio ^ (2 * N)) := by
    unfold specRatio
    rw [pow_div_f S.specGap (ne_of_gt_f S.lam_pos) (2 * N)]
    have hlam2 : S.lam ^ (2 * N) = (S.lam ^ N) * (S.lam ^ N) := pow_two_mul_split S.lam N
    rw [hlam2]
    have hcne : S.perronOverlapSq b ≠ 0 := ne_of_gt_f hc
    have hlne : S.lam ^ N ≠ 0 := ne_of_gt_f hlamN
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    grind
  rw [hlhs, ← hrhs]; exact h1

/-- **Theorem 23 (`psd_partition_lower_all_N`)**: When `K` is positive semidefinite (all
    eigenvalues `>= 0`), `Z_N >= c^2 * lam^N` holds for ALL `N >= 0` with ZERO threshold (`N_0 = 0`)! -/
theorem psd_partition_lower_all_N (hpsd : ∀ j, (0 : F) ≤ S.evals j) (N : Nat) (b : Fin n → F) :
    S.perronOverlapSq b * (S.lam ^ N) ≤ inner b (matPowAct K N b) := by
  rw [S.quadForm_split N b, S.spectral_bilin N (S.fluctPart b) (S.fluctPart b)]
  have hnn : (0 : F) ≤ finSum n (fun j =>
      S.evals j ^ N * (inner (S.evecs j) (S.fluctPart b) * inner (S.evecs j) (S.fluctPart b)) /
        normSq (S.evecs j)) :=
    finSum_nonneg (fun j =>
      div_nonneg_f
        (mul_nonneg_f (pow_nonneg_f (hpsd j) N) (sq_nonneg_f _))
        (S.evecs_normSq_pos j))
  have h := add_le_add_left_f hnn (S.perronOverlapSq b * S.lam ^ N)
  have e : S.perronOverlapSq b * S.lam ^ N + 0 = S.perronOverlapSq b * S.lam ^ N := by grind
  rw [e] at h; exact h

/-- **Theorem 24 (`psd_corr_decay_all_N`)**: Zero-threshold (`N_0 = 0`), factor-2 sharper
    correlation decay for every PSD kernel `K >= 0` and ALL `N >= 0`. -/
theorem psd_corr_decay_all_N (hpsd : ∀ j, (0 : F) ≤ S.evals j)
    {b : Fin n → F} (hb : ∀ x, (0 : F) < b x) (N : Nat)
    {a1 a2 : Fin n → F} (hperp1 : inner S.v a1 = 0) :
    (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) *
      (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) ≤
    (normSq a1 * normSq a2 / (S.perronOverlapSq b * S.perronOverlapSq b)) *
      (S.specRatio ^ (2 * N)) := by
  have hc : (0 : F) < S.perronOverlapSq b := S.perronOverlapSq_pos hb
  have hlamN : (0 : F) < S.lam ^ N := pow_pos_f S.lam_pos N
  have hZlo : S.perronOverlapSq b * S.lam ^ N ≤ inner b (matPowAct K N b) :=
    S.psd_partition_lower_all_N hpsd N b
  have hZpos : (0 : F) < inner b (matPowAct K N b) :=
    lt_of_lt_of_le_f (OrdField.mul_pos hc hlamN) hZlo
  have hZsq : (S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N) ≤
              inner b (matPowAct K N b) * inner b (matPowAct K N b) :=
    mul_le_mul_f hZlo hZlo (le_of_lt_f (OrdField.mul_pos hc hlamN)) (le_of_lt_f hZpos)
  have hnum := S.bilin_iter_bound_sq N hperp1 a2
  have hnum_nn : (0 : F) ≤ S.specGap ^ (2 * N) * normSq a1 * normSq a2 :=
    mul_nonneg_f (mul_nonneg_f (pow_nonneg_f S.specGap_nonneg (2 * N)) (normSq_nonneg a1)) (normSq_nonneg a2)
  have hden_pos : (0 : F) < (S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N) :=
    sq_pos_of_ne_zero_f (ne_of_gt_f (OrdField.mul_pos hc hlamN))
  have h1 : inner a1 (matPowAct K N a2) * inner a1 (matPowAct K N a2) /
              (inner b (matPowAct K N b) * inner b (matPowAct K N b)) ≤
            (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
              ((S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N)) := by
    have hstep1 := div_le_div_of_pos_f hnum (sq_pos_of_ne_zero_f (ne_of_gt_f hZpos))
    have hstep2 : (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                    (inner b (matPowAct K N b) * inner b (matPowAct K N b)) ≤
                  (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                    ((S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N)) := by
      have hZsq_pos := sq_pos_of_ne_zero_f (ne_of_gt_f hZpos)
      rw [div_le_iff_of_pos_f hZsq_pos]
      have h2 := mul_le_mul_of_nonneg_left_f hZsq (div_nonneg_f hnum_nn hden_pos)
      have hne_d : (S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N) ≠ 0 :=
        ne_of_gt_f hden_pos
      have e : S.specGap ^ (2 * N) * normSq a1 * normSq a2 /
                ((S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N)) *
                ((S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N)) =
               S.specGap ^ (2 * N) * normSq a1 * normSq a2 := by grind
      rw [e] at h2; exact h2
    exact le_trans_f hstep1 hstep2
  have hlhs : (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) *
                (inner a1 (matPowAct K N a2) / inner b (matPowAct K N b)) =
              inner a1 (matPowAct K N a2) * inner a1 (matPowAct K N a2) /
                (inner b (matPowAct K N b) * inner b (matPowAct K N b)) := by
    have hne : inner b (matPowAct K N b) ≠ 0 := ne_of_gt_f hZpos
    grind
  have hrhs : (S.specGap ^ (2 * N) * normSq a1 * normSq a2) /
                ((S.perronOverlapSq b * S.lam ^ N) * (S.perronOverlapSq b * S.lam ^ N)) =
              (normSq a1 * normSq a2 / (S.perronOverlapSq b * S.perronOverlapSq b)) *
                (S.specRatio ^ (2 * N)) := by
    unfold specRatio
    rw [pow_div_f S.specGap (ne_of_gt_f S.lam_pos) (2 * N)]
    have hlam2 : S.lam ^ (2 * N) = (S.lam ^ N) * (S.lam ^ N) := pow_two_mul_split S.lam N
    rw [hlam2]
    have hcne : S.perronOverlapSq b ≠ 0 := ne_of_gt_f hc
    have hlne : S.lam ^ N ≠ 0 := ne_of_gt_f hlamN
    grind
  rw [hlhs, ← hrhs]; exact h1

/-- Connected two-point Gibbs covariance `Cov_N(a1, a2)` for arbitrary dressed observables `a1, a2`
    and dressed constant `b`. -/
def connectedCov (K : Fin n → Fin n → F) (N : Nat) (b a1 a2 : Fin n → F) : F :=
  let Z := inner b (matPowAct K N b)
  inner a1 (matPowAct K N a2) / Z -
    (inner a1 (matPowAct K N b) / Z) * (inner b (matPowAct K N a2) / Z)

/-- Boundary-centered dressed observable `a_tilde = a - (<v,a>/<v,b>) * b`, automatically in `v^⊥`. -/
def centeredObs (b a : Fin n → F) : Fin n → F :=
  fun i => a i - (inner S.v a / inner S.v b) * b i

theorem centeredObs_perp {b : Fin n → F} (hb : ∀ x, (0 : F) < b x) (a : Fin n → F) :
    inner S.v (S.centeredObs b a) = 0 := by
  unfold centeredObs
  rw [inner_sub_right, inner_smul_right]
  have hin : (0 : F) < inner S.v b :=
    finSum_pos_of_nonneg_exists_pos
      (fun x => le_of_lt_f (OrdField.mul_pos (S.v_pos x) (hb x)))
      ⟨0, S.n_pos⟩ (OrdField.mul_pos (S.v_pos ⟨0, S.n_pos⟩) (hb ⟨0, S.n_pos⟩))
  have hne : inner S.v b ≠ 0 := ne_of_gt_f hin
  grind

/-- **Theorem 25 (`connectedCov_shift_invariance`)**: Shifting `a1, a2` by arbitrary multiples of `b`
    leaves `Cov_N` invariant, so `Cov_N(a1, a2) = Cov_N(a1_tilde, a2_tilde)`. -/
theorem connectedCov_shift_invariance (N : Nat) {b : Fin n → F}
    (hZ : inner b (matPowAct K N b) ≠ 0) (a1 a2 : Fin n → F) (m1 m2 : F) :
    connectedCov K N b a1 a2 =
    connectedCov K N b (fun i => a1 i - m1 * b i) (fun i => a2 i - m2 * b i) := by
  unfold connectedCov
  dsimp only
  have h1 : inner (fun i => a1 i - m1 * b i) (matPowAct K N (fun i => a2 i - m2 * b i)) =
            inner a1 (matPowAct K N a2) - m2 * inner a1 (matPowAct K N b) -
            m1 * inner b (matPowAct K N a2) + m1 * m2 * inner b (matPowAct K N b) := by
    have hsub : matPowAct K N (fun i => a2 i - m2 * b i) =
                fun i => matPowAct K N a2 i - m2 * matPowAct K N b i := by
      have ha : (fun i => a2 i - m2 * b i) = (fun i => a2 i + (-m2) * b i) := by
        funext i; grind
      rw [ha, matPowAct_add, matPowAct_smul]; funext i; grind
    rw [hsub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    grind
  have h2 : inner (fun i => a1 i - m1 * b i) (matPowAct K N b) =
            inner a1 (matPowAct K N b) - m1 * inner b (matPowAct K N b) := by
    rw [inner_sub_left, inner_smul_left]
  have h3 : inner b (matPowAct K N (fun i => a2 i - m2 * b i)) =
            inner b (matPowAct K N a2) - m2 * inner b (matPowAct K N b) := by
    have ha : (fun i => a2 i - m2 * b i) = (fun i => a2 i + (-m2) * b i) := by
      funext i; grind
    rw [ha, matPowAct_add, matPowAct_smul, inner_add_right, inner_smul_right]; grind
  rw [h1, h2, h3]
  grind

/-- **Theorem 26 (`connectedCov_diag_psd_all_N`)**: Unconditional connected-covariance decay for
    **ARBITRARY** observable `a` (ZERO orthogonality hypothesis on `a`!) when `K >= 0`,
    valid for ALL `N >= 0`: `|Cov_N(a,a)| <= (||a_tilde||^2 * Z_0 / c^4) * specRatio^N`. -/
theorem connectedCov_diag_psd_all_N (hpsd : ∀ j, (0 : F) ≤ S.evals j)
    {b : Fin n → F} (hb : ∀ x, (0 : F) < b x) (N : Nat) (a : Fin n → F) :
    absF (connectedCov K N b a a) ≤
    (normSq (S.centeredObs b a) * normSq b / (S.perronOverlapSq b * S.perronOverlapSq b)) *
      (S.specRatio ^ N) := by
  have hc : (0 : F) < S.perronOverlapSq b := S.perronOverlapSq_pos hb
  have hlamN : (0 : F) < S.lam ^ N := pow_pos_f S.lam_pos N
  have hZlo : S.perronOverlapSq b * S.lam ^ N ≤ inner b (matPowAct K N b) :=
    S.psd_partition_lower_all_N hpsd N b
  have hZpos : (0 : F) < inner b (matPowAct K N b) :=
    lt_of_lt_of_le_f (OrdField.mul_pos hc hlamN) hZlo
  have hZne : inner b (matPowAct K N b) ≠ 0 := ne_of_gt_f hZpos
  let atil := S.centeredObs b a
  have hperp : inner S.v atil = 0 := S.centeredObs_perp hb a
  have hshift := connectedCov_shift_invariance (K := K) N hZne a a (inner S.v a / inner S.v b) (inner S.v a / inner S.v b)
  change connectedCov K N b a a = connectedCov K N b atil atil at hshift
  rw [hshift]
  unfold connectedCov
  dsimp only
  have ht1 : absF (inner atil (matPowAct K N atil) / inner b (matPowAct K N b)) ≤
             (normSq atil / S.perronOverlapSq b) * (S.specRatio ^ N) := by
    have habs_num := S.quadForm_fluct_abs_le N hperp
    have hdiv1 : absF (inner atil (matPowAct K N atil) / inner b (matPowAct K N b)) =
                 absF (inner atil (matPowAct K N atil)) / inner b (matPowAct K N b) := by
      have e : inner atil (matPowAct K N atil) / inner b (matPowAct K N b) =
               inner atil (matPowAct K N atil) * (inner b (matPowAct K N b))⁻¹ := by grind
      rw [e, absF_mul, absF_of_nonneg (le_of_lt_f (inv_pos_f hZpos))]; grind
    rw [hdiv1]
    have hstep1 := div_le_div_of_pos_f habs_num hZpos
    have hstep2 : (S.specGap ^ N * normSq atil) / inner b (matPowAct K N b) ≤
                  (S.specGap ^ N * normSq atil) / (S.perronOverlapSq b * S.lam ^ N) := by
      rw [div_le_iff_of_pos_f hZpos]
      have hnum_nn := mul_nonneg_f (pow_nonneg_f S.specGap_nonneg N) (normSq_nonneg atil)
      have hm := mul_le_mul_of_nonneg_left_f hZlo (div_nonneg_f hnum_nn (OrdField.mul_pos hc hlamN))
      have hne_d : S.perronOverlapSq b * S.lam ^ N ≠ 0 := ne_of_gt_f (OrdField.mul_pos hc hlamN)
      have e : S.specGap ^ N * normSq atil / (S.perronOverlapSq b * S.lam ^ N) *
                (S.perronOverlapSq b * S.lam ^ N) = S.specGap ^ N * normSq atil := by grind
      rw [e] at hm; exact hm
    have heq : (S.specGap ^ N * normSq atil) / (S.perronOverlapSq b * S.lam ^ N) =
               (normSq atil / S.perronOverlapSq b) * (S.specRatio ^ N) := by
      unfold specRatio
      rw [pow_div_f S.specGap (ne_of_gt_f S.lam_pos) N]
      have hcne : S.perronOverlapSq b ≠ 0 := ne_of_gt_f hc
      have hlne : S.lam ^ N ≠ 0 := ne_of_gt_f hlamN
      grind
    rw [← heq]; exact le_trans_f hstep1 hstep2
  have hsym_ab : inner b (matPowAct K N atil) = inner atil (matPowAct K N b) := by
    rw [inner_comm, matPowAct_symm S.K_symm N, inner_comm]
  have hred_ub : inner atil (matPowAct K N b) = inner atil (matPowAct K N (S.fluctPart b)) := by
    let α := inner S.v b / normSq S.v
    have hb_eq : b = fun i => α * S.v i + S.fluctPart b i := by
      funext i; simp only [fluctPart, α]; grind
    have hKv : matPowAct K N S.v = fun i => S.lam ^ N * S.v i := matPowAct_eigen S.Perron_eq N
    calc inner atil (matPowAct K N b)
        = inner atil (matPowAct K N (fun i => α * S.v i + S.fluctPart b i)) := by rw [← hb_eq]
      _ = α * (S.lam ^ N * inner atil S.v) + inner atil (matPowAct K N (S.fluctPart b)) := by
          rw [matPowAct_add, matPowAct_smul, hKv, inner_add_right, inner_smul_right, inner_smul_right]
      _ = inner atil (matPowAct K N (S.fluctPart b)) := by
          rw [inner_comm atil S.v, hperp]; grind
  have ht2 : absF ((inner atil (matPowAct K N b) / inner b (matPowAct K N b)) *
                   (inner b (matPowAct K N atil) / inner b (matPowAct K N b))) ≤
             (normSq atil * normSq (S.fluctPart b) / (S.perronOverlapSq b * S.perronOverlapSq b)) *
               (S.specRatio ^ N) := by
    rw [hsym_ab, hred_ub, absF_of_nonneg (sq_nonneg_f _)]
    have hsq := S.psd_corr_decay_all_N hpsd hb N (a1 := atil) (a2 := S.fluctPart b) hperp
    have hrpow : S.specRatio ^ (2 * N) ≤ S.specRatio ^ N := by
      have hle1 : S.specRatio ^ N ≤ 1 := by
        have h := pow_le_pow_f S.specRatio_nonneg (le_of_lt_f S.specRatio_lt_one) N
        rw [one_pow_f N] at h; exact h
      have e2 : S.specRatio ^ (2 * N) = S.specRatio ^ N * S.specRatio ^ N :=
        pow_two_mul_split S.specRatio N
      rw [e2]
      have hm := mul_le_mul_of_nonneg_right_f hle1 (pow_nonneg_f S.specRatio_nonneg N)
      have e : (1 : F) * S.specRatio ^ N = S.specRatio ^ N := by grind
      rw [e] at hm; exact hm
    have hcoeff_nn : (0 : F) ≤ normSq atil * normSq (S.fluctPart b) / (S.perronOverlapSq b * S.perronOverlapSq b) :=
      div_nonneg_f (mul_nonneg_f (normSq_nonneg _) (normSq_nonneg _)) (OrdField.mul_pos hc hc)
    exact le_trans_f hsq (mul_le_mul_of_nonneg_left_f hrpow hcoeff_nn)
  have htri : absF (inner atil (matPowAct K N atil) / inner b (matPowAct K N b) -
                    (inner atil (matPowAct K N b) / inner b (matPowAct K N b)) *
                    (inner b (matPowAct K N atil) / inner b (matPowAct K N b))) ≤
              absF (inner atil (matPowAct K N atil) / inner b (matPowAct K N b)) +
              absF ((inner atil (matPowAct K N b) / inner b (matPowAct K N b)) *
                    (inner b (matPowAct K N atil) / inner b (matPowAct K N b))) := by
    have e : inner atil (matPowAct K N atil) / inner b (matPowAct K N b) -
             (inner atil (matPowAct K N b) / inner b (matPowAct K N b)) *
             (inner b (matPowAct K N atil) / inner b (matPowAct K N b)) =
             inner atil (matPowAct K N atil) / inner b (matPowAct K N b) +
             -((inner atil (matPowAct K N b) / inner b (matPowAct K N b)) *
               (inner b (matPowAct K N atil) / inner b (matPowAct K N b))) := by grind
    rw [e]
    exact le_trans_f (absF_add_le _ _) (by rw [absF_neg]; exact le_refl_f _)
  have hsum := le_trans_f htri (add_le_add_f ht1 ht2)
  have hpyth := S.pythagorean_split b
  have hcomb : (normSq atil / S.perronOverlapSq b) * S.specRatio ^ N +
               (normSq atil * normSq (S.fluctPart b) / (S.perronOverlapSq b * S.perronOverlapSq b)) * S.specRatio ^ N =
               (normSq atil * normSq b / (S.perronOverlapSq b * S.perronOverlapSq b)) * S.specRatio ^ N := by
    rw [hpyth]
    have hcne : S.perronOverlapSq b ≠ 0 := ne_of_gt_f hc
    grind
  rw [hcomb] at hsum; exact hsum

end OrthogonalSpectralData

end SpectralModulus

/-! ### Concrete All-Rational Indefinite Witness Separating Rayleigh Quotient from `specGap` -/

section IndefiniteWitness

/-- `K_neg = [[1, 3], [3, 1]]` over `QField`: strictly positive symmetric, eigenvalues `4` and `-2`,
    so `specGap = 2`, `specRatio = 1/2`, whereas the Rayleigh quotient on `v^⊥` is `-2 < 2`. -/
def K_neg (x y : Fin 2) : QField :=
  if x = y then 1 else 3

def v_neg (_ : Fin 2) : QField := 1
def e1_neg (x : Fin 2) : QField := if x.val = 0 then 1 else -1

private theorem qf_pos_of_nat {k : Nat} (hk : 0 < k) : (0 : QField) < (k : QField) := by
  change (0 : Int) * 1 < (k : Int) * 1; omega

private theorem qf_pos_2 : (0 : QField) < 2 := qf_pos_of_nat (k := 2) (by omega)
private theorem qf_pos_3 : (0 : QField) < 3 := qf_pos_of_nat (k := 3) (by omega)
private theorem qf_pos_4 : (0 : QField) < 4 := qf_pos_of_nat (k := 4) (by omega)
private theorem qf_pos_6 : (0 : QField) < 6 := qf_pos_of_nat (k := 6) (by omega)

private theorem finSum2_eq {F : Type} [OrdField F] (f : Fin 2 → F) :
    finSum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum]; grind

/-- **Theorem 27 (`K_neg_spectral_data` & `rayleigh_strictly_lt_specGap_witness`)**:
    Constructive `OrthogonalSpectralData` inhabitant over `QField` proving non-vacuity of the
    abstract framework and separating the Rayleigh quotient (`-2`) from the operator modulus (`2`). -/
def K_neg_spectral_data : OrthogonalSpectralData 2 K_neg where
  n_pos := by omega
  K_pos := fun x y => by
    unfold K_neg
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact OrdField.zero_lt_one
    · simp only [h, ↓reduceIte]; exact qf_pos_3
  K_symm := fun x y => by
    unfold K_neg
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := fun hc => h hc.symm; simp only [h, h', ↓reduceIte]
  v := v_neg
  lam := 4
  v_pos := fun _ => OrdField.zero_lt_one
  Perron_eq := by
    funext x; unfold matVec K_neg v_neg
    rw [finSum2_eq]
    match x with
    | ⟨0, _⟩ =>
      have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by intro h; cases h
      simp only [h01, ↓reduceIte]; grind
    | ⟨1, _⟩ =>
      have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [h10, ↓reduceIte]; grind
  evals := fun j => if j.val = 0 then 4 else -2
  evecs := fun j => if j.val = 0 then v_neg else e1_neg
  evecs_normSq_pos := fun j => by
    match j with
    | ⟨0, _⟩ =>
      change (0 : QField) < normSq v_neg
      unfold normSq inner v_neg; rw [finSum2_eq]
      have e : (1 : QField) * 1 + 1 * 1 = 2 := by grind
      rw [e]; exact qf_pos_2
    | ⟨1, _⟩ =>
      change (0 : QField) < normSq e1_neg
      unfold normSq inner e1_neg; rw [finSum2_eq]; simp only [↓reduceIte, Nat.one_ne_zero]
      have e : (1 : QField) * 1 + (-1) * (-1) = 2 := by grind
      rw [e]; exact qf_pos_2
  evecs_eigen := fun j => by
    match j with
    | ⟨0, _⟩ =>
      change matVec K_neg v_neg = fun x => (4 : QField) * v_neg x
      funext x; unfold matVec K_neg v_neg; rw [finSum2_eq]
      match x with
      | ⟨0, _⟩ => simp; grind
      | ⟨1, _⟩ => simp; grind
    | ⟨1, _⟩ =>
      change matVec K_neg e1_neg = fun x => (-2 : QField) * e1_neg x
      funext x; unfold matVec K_neg e1_neg; rw [finSum2_eq]
      match x with
      | ⟨0, _⟩ => simp; grind
      | ⟨1, _⟩ => simp; grind
  parseval_normSq := fun u => by
    unfold normSq inner
    rw [finSum2_eq, finSum2_eq]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [finSum2_eq, finSum2_eq, finSum2_eq, finSum2_eq]
    simp only [v_neg, e1_neg, Nat.one_ne_zero, ↓reduceIte]
    have h2 : (2 : QField) ≠ 0 := ne_of_gt_f qf_pos_2
    grind
  spectral_bilin := fun N u w => by
    have h2 : (2 : QField) ≠ 0 := ne_of_gt_f qf_pos_2
    have hdecomp : ∀ x : Fin 2, w x = ((w ⟨0, by omega⟩ + w ⟨1, by omega⟩) / 2) * v_neg x +
                                      ((w ⟨0, by omega⟩ - w ⟨1, by omega⟩) / 2) * e1_neg x := by
      intro x
      match x with
      | ⟨0, _⟩ => simp [v_neg, e1_neg]; grind
      | ⟨1, _⟩ => simp [v_neg, e1_neg]; grind
    have hweq : w = fun x => ((w ⟨0, by omega⟩ + w ⟨1, by omega⟩) / 2) * v_neg x +
                             ((w ⟨0, by omega⟩ - w ⟨1, by omega⟩) / 2) * e1_neg x := funext hdecomp
    have hev0 : matVec K_neg v_neg = fun x => (4 : QField) * v_neg x := by
      funext x; unfold matVec K_neg v_neg; rw [finSum2_eq]
      match x with
      | ⟨0, _⟩ => simp; grind
      | ⟨1, _⟩ => simp; grind
    have hev1 : matVec K_neg e1_neg = fun x => (-2 : QField) * e1_neg x := by
      funext x; unfold matVec K_neg e1_neg; rw [finSum2_eq]
      match x with
      | ⟨0, _⟩ => simp; grind
      | ⟨1, _⟩ => simp; grind
    rw [hweq, matPowAct_add, matPowAct_smul, matPowAct_smul,
        matPowAct_eigen hev0 N, matPowAct_eigen hev1 N]
    simp only [inner, normSq, finSum2_eq, v_neg, e1_neg, Nat.one_ne_zero, ↓reduceIte]
    grind

theorem rayleigh_strictly_lt_specGap_witness :
    K_neg_spectral_data.specGap = 2 ∧
    K_neg_spectral_data.specRatio = (1 : QField) / 2 ∧
    inner v_neg e1_neg = 0 ∧
    inner e1_neg (matVec K_neg e1_neg) / normSq e1_neg = -2 ∧
    inner e1_neg (matVec K_neg e1_neg) / normSq e1_neg < K_neg_spectral_data.specGap := by
  have hsg : K_neg_spectral_data.specGap = 2 := by
    have h0 : K_neg_spectral_data.nonTopAbs ⟨0, by omega⟩ = 0 := by
      unfold OrthogonalSpectralData.nonTopAbs
      have heq : K_neg_spectral_data.evals ⟨0, by omega⟩ = K_neg_spectral_data.lam := rfl
      simp only [heq, ↓reduceIte]
    have h1 : K_neg_spectral_data.nonTopAbs ⟨1, by omega⟩ = 2 := by
      unfold OrthogonalSpectralData.nonTopAbs
      have hne : K_neg_spectral_data.evals ⟨1, by omega⟩ ≠ K_neg_spectral_data.lam := by
        change (-2 : QField) ≠ 4
        intro h
        have h6 : (0 : QField) < 6 := qf_pos_6
        have e : (6 : QField) = (4 : QField) - (-2) := by grind
        rw [e, h] at h6
        have e0 : (4 : QField) - 4 = 0 := by grind
        rw [e0] at h6; exact OrdField.lt_irrefl 0 h6
      simp only [hne, ↓reduceIte]
      change absF (-2 : QField) = 2
      rw [absF_neg, absF_of_nonneg (le_of_lt_f qf_pos_2)]
    change maxF (K_neg_spectral_data.nonTopAbs ⟨0, by omega⟩) (K_neg_spectral_data.nonTopAbs ⟨1, by omega⟩) = 2
    rw [h0, h1]
    unfold maxF
    have hle : (0 : QField) ≤ 2 := le_of_lt_f qf_pos_2
    simp only [hle, ↓reduceIte]
  have hrat : K_neg_spectral_data.specRatio = (1 : QField) / 2 := by
    unfold OrthogonalSpectralData.specRatio; rw [hsg]
    change (2 : QField) / 4 = 1 / 2
    have h4 : (4 : QField) ≠ 0 := ne_of_gt_f qf_pos_4
    have h2 : (2 : QField) ≠ 0 := ne_of_gt_f qf_pos_2
    grind
  have hperp : inner v_neg e1_neg = 0 := by
    unfold inner v_neg e1_neg; rw [finSum2_eq]; simp; grind
  have hray : inner e1_neg (matVec K_neg e1_neg) / normSq e1_neg = -2 := by
    have hev1 := K_neg_spectral_data.evecs_eigen ⟨1, by omega⟩
    change matVec K_neg e1_neg = fun x => (-2 : QField) * e1_neg x at hev1
    rw [hev1, inner_smul_right]
    change (-2 : QField) * normSq e1_neg / normSq e1_neg = -2
    have hn : normSq e1_neg ≠ 0 := ne_of_gt_f (K_neg_spectral_data.evecs_normSq_pos ⟨1, by omega⟩)
    grind
  refine ⟨hsg, hrat, hperp, hray, ?_⟩
  rw [hray, hsg]
  apply lt_of_sub_pos_f
  have e : (2 : QField) - (-2) = 4 := by grind
  rw [e]; exact qf_pos_4

end IndefiniteWitness

end FluctuationModulus
