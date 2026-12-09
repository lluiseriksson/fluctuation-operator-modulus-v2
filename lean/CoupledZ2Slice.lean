/-
  CoupledZ2Slice.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-1A7WS4SDF0894BPS v2:
    (1) Recursive Kronecker temporal kernel J_{L,p,q} on Z_2^L = Fin (2^L),
        exact Walsh-Hadamard eigen-decomposition, Parseval identity, and strict
        positive definiteness of J_{L,p,q} and K_{L,p,q,s} = D_s J_{L,p,q} D_s for ALL L >= 0
    (2) Zero-threshold (N_0 = 0), factor-2 sharper correlation decay & unconditional
        connected-covariance decay on the coupled Z_2^L slice for all p > q > 0, s > 0
    (3) Decoupled (gamma = 0) uniform-in-L spectral ratio bound (p - q) / (p + q) = tanh(beta)
    (4) Z_2 spin-flip parity symmetry: vacuum evenness v(flip x) = v(x), automatic
        orthogonality of every odd observable (without knowing v), and exact
        Parity-Dirichlet variational lower bound on specRatio
    (5) Frobenius Perron upper bound and general-L strong-coupling collapse lower bound
        specRatio >= (p^L - q^L) / (p^L + q^L + (2^L - 2) * eps * p^L)
    (6) Harmonic-Mean Ostrowski Congruence Upper Bound:
        specRatio(D_s J D_s) <= (w_max / H(w)) * specRatio(J)
        and its specialization specRatio(K_{L,p,q,s}) <= (w_max / H(w)) * (p - q) / (p + q)
    (7) Complete all-rational L = 2 coupled Z_2^2 OrthogonalSpectralData witness over QField
        for (p = 7, q = 4, s+ = 4, s- = 1) yielding exact integer eigenvalues
        (1089, 528, 33, 16), specRatio = 16/33, and c^2 = 36450/1073
-/

import ModulusCore

namespace FluctuationModulus

open Classical

section CoupledZ2

variable {F : Type} [OrdField F]

/-! ### Even/Odd Finite Sum Splitting & Spin-Flip Involution -/

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → F) :
    finSum m f = finSum n (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

/-- Split a finite sum over `2 * m` into `m` even/odd pairs. -/
theorem finSum_two_mul {m : Nat} (f : Fin (2 * m) → F) :
    finSum (2 * m) f =
    finSum m (fun k => f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (a : Nat) (g : Fin (a + 2) → F),
        finSum (a + 2) g = finSum a (fun i => g ⟨i.val, by omega⟩) +
                           (g ⟨a, by omega⟩ + g ⟨a + 1, by omega⟩) := by
      intro a g
      change (finSum a (fun i => g ⟨i.val, by omega⟩) + g ⟨a, by omega⟩) + g ⟨a + 1, by omega⟩ =
             finSum a (fun i => g ⟨i.val, by omega⟩) + (g ⟨a, by omega⟩ + g ⟨a + 1, by omega⟩)
      grind
    have h1 := finSum_cast (show 2 * (k + 1) = 2 * k + 2 by omega) f
    rw [h1, hsplit (2 * k), ih]
    rfl

theorem pow2_pos (L : Nat) : 0 < 2 ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

theorem pow2_succ_eq (L : Nat) : 2 ^ (L + 1) = 2 * 2 ^ L := by
  have : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
  omega

/-- Reindexing `finSum (2^(L+1))` as a sum over `Fin (2^L)` of even (`2k`) and odd (`2k+1`) pairs. -/
theorem finSum_pow2_succ (L : Nat) (f : Fin (2 ^ (L + 1)) → F) :
    finSum (2 ^ (L + 1)) f =
    finSum (2 ^ L) (fun k => f ⟨2 * k.val, by have := k.isLt; have := pow2_succ_eq L; omega⟩ +
                             f ⟨2 * k.val + 1, by have := k.isLt; have := pow2_succ_eq L; omega⟩) := by
  rw [finSum_cast (pow2_succ_eq L) f, finSum_two_mul]

/-- Global spin-flip involution on `Fin (2^L)`: `x ↦ 2^L - 1 - x`. -/
def flipIdx (L : Nat) (x : Fin (2 ^ L)) : Fin (2 ^ L) :=
  ⟨2 ^ L - 1 - x.val, by have := pow2_pos L; omega⟩

theorem flipIdx_invol (L : Nat) (x : Fin (2 ^ L)) : flipIdx L (flipIdx L x) = x := by
  apply Fin.ext
  dsimp [flipIdx]
  have := x.isLt
  have := pow2_pos L
  omega

/-- Bit-count (Hamming weight) of `S < 2^L`. -/
def popcount : (L : Nat) → Fin (2 ^ L) → Nat
  | 0, _ => 0
  | L + 1, S =>
      (S.val % 2) + popcount L ⟨S.val / 2, by have := S.isLt; have := pow2_succ_eq L; omega⟩

theorem popcount_le (L : Nat) (S : Fin (2 ^ L)) : popcount L S ≤ L := by
  induction L with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount]
    have h1 := ih ⟨S.val / 2, by have := S.isLt; have := pow2_succ_eq k; omega⟩
    omega

theorem popcount_eq_zero_iff (L : Nat) (S : Fin (2 ^ L)) : popcount L S = 0 ↔ S.val = 0 := by
  induction L with
  | zero =>
    have hlt : S.val < 1 := S.isLt
    constructor
    · intro _; omega
    · intro _; rfl
  | succ k ih =>
    simp only [popcount]
    have h1 := ih ⟨S.val / 2, by have := S.isLt; have := pow2_succ_eq k; omega⟩
    constructor
    · intro h
      have hmod : S.val % 2 = 0 := by omega
      have hdiv : S.val / 2 = 0 := h1.mp (by omega)
      omega
    · intro h
      have hmod : S.val % 2 = 0 := by omega
      have hdiv : S.val / 2 = 0 := by omega
      have hpc := h1.mpr hdiv
      omega

/-- Recursive Kronecker temporal kernel `J_{L,p,q}(x, y) = ∏_i (p if σ_i(x)=σ_i(y) else q)`. -/
def z2Ker : (L : Nat) → F → F → Fin (2 ^ L) → Fin (2 ^ L) → F
  | 0, _, _, _, _ => 1
  | L + 1, p, q, x, y =>
      (if x.val % 2 = y.val % 2 then p else q) *
      z2Ker L p q ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq L; omega⟩
                  ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq L; omega⟩

/-- Recursive Walsh-Hadamard character `χ_S(x) ∈ {-1, +1}` on `Fin (2^L)`. -/
def walsh : (L : Nat) → Fin (2 ^ L) → Fin (2 ^ L) → F
  | 0, _, _ => 1
  | L + 1, S, x =>
      (if S.val % 2 = 1 ∧ x.val % 2 = 1 then -1 else 1) *
      walsh L ⟨S.val / 2, by have := S.isLt; have := pow2_succ_eq L; omega⟩
              ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq L; omega⟩

/-- Exact Walsh eigenvalue `μ_S = (p + q)^(L - |S|) * (p - q)^|S|`. -/
def walshEval (L : Nat) (p q : F) (S : Fin (2 ^ L)) : F :=
  (p + q) ^ (L - popcount L S) * (p - q) ^ (popcount L S)

theorem walsh_zero (L : Nat) : walsh (F := F) L ⟨0, pow2_pos L⟩ = constOne (F := F) (2 ^ L) := by
  funext x
  induction L with
  | zero => rfl
  | succ k ih =>
    change (if (0 : Nat) % 2 = 1 ∧ x.val % 2 = 1 then (-1 : F) else 1) *
           walsh (F := F) k ⟨0 / 2, by have := pow2_pos (k + 1); have := pow2_succ_eq k; omega⟩
             ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩ = (1 : F)
    have hd : (⟨0 / 2, by have := pow2_pos (k + 1); have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = ⟨0, pow2_pos k⟩ := rfl
    have h0 : ¬ ((0 : Nat) % 2 = 1 ∧ x.val % 2 = 1) := by omega
    rw [hd, ih ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩]
    simp only [h0, constOne, ↓reduceIte]; grind

/-- **Theorem 28 (`z2Ker_pos`, `z2Ker_symm`, `z2Ker_flip_invar`)**:
    Strict positivity, symmetry, and global spin-flip invariance of `J_{L,p,q}` for all `L`. -/
theorem z2Ker_pos (L : Nat) {p q : F} (hp : (0 : F) < p) (hq : (0 : F) < q)
    (x y : Fin (2 ^ L)) : (0 : F) < z2Ker L p q x y := by
  induction L with
  | zero => exact OrdField.zero_lt_one
  | succ k ih =>
    simp only [z2Ker]
    apply OrdField.mul_pos
    · split
      · exact hp
      · exact hq
    · exact ih _ _

theorem z2Ker_symm (L : Nat) (p q : F) (x y : Fin (2 ^ L)) :
    z2Ker L p q x y = z2Ker L p q y x := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [z2Ker]
    rw [ih]
    by_cases h : x.val % 2 = y.val % 2
    · rw [h]
    · have h' : y.val % 2 ≠ x.val % 2 := fun hc => h hc.symm
      simp only [h, h', ↓reduceIte]

theorem z2Ker_flip_invar (L : Nat) (p q : F) (x y : Fin (2 ^ L)) :
    z2Ker L p q (flipIdx L x) (flipIdx L y) = z2Ker L p q x y := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [z2Ker]
    have hdivx : (flipIdx (k + 1) x).val / 2 = (flipIdx k ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩).val := by
      dsimp [flipIdx]; have := pow2_succ_eq k; have := pow2_pos k; have := x.isLt; omega
    have hdivy : (flipIdx (k + 1) y).val / 2 = (flipIdx k ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq k; omega⟩).val := by
      dsimp [flipIdx]; have := pow2_succ_eq k; have := pow2_pos k; have := y.isLt; omega
    have hmod_iff : ((flipIdx (k + 1) x).val % 2 = (flipIdx (k + 1) y).val % 2) ↔ (x.val % 2 = y.val % 2) := by
      dsimp [flipIdx]; have := pow2_succ_eq k; have := pow2_pos k; have := x.isLt; have := y.isLt; omega
    have hfx : (⟨(flipIdx (k + 1) x).val / 2, by have := (flipIdx (k + 1) x).isLt; have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) =
               flipIdx k ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩ := Fin.ext hdivx
    have hfy : (⟨(flipIdx (k + 1) y).val / 2, by have := (flipIdx (k + 1) y).isLt; have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) =
               flipIdx k ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq k; omega⟩ := Fin.ext hdivy
    rw [hfx, hfy, ih]
    congr 1
    split <;> split <;> first | rfl | (exfalso; exact ‹¬ _› (hmod_iff.mp ‹_›)) | (exfalso; exact ‹¬ _› (hmod_iff.mpr ‹_›))

theorem z2Ker_diag (L : Nat) (p q : F) (x : Fin (2 ^ L)) :
    z2Ker L p q x x = p ^ L := by
  induction L with
  | zero => simp [z2Ker]; grind
  | succ k ih =>
    simp only [z2Ker, ↓reduceIte]
    rw [ih]
    have e : p ^ (k + 1) = p ^ k * p := by grind
    rw [e]; grind

theorem z2Ker_antipodal (L : Nat) (p q : F) (x : Fin (2 ^ L)) :
    z2Ker L p q x (flipIdx L x) = q ^ L := by
  induction L with
  | zero => simp [z2Ker]; grind
  | succ k ih =>
    simp only [z2Ker]
    have hneq : x.val % 2 ≠ (flipIdx (k + 1) x).val % 2 := by
      dsimp [flipIdx]; have := pow2_succ_eq k; have := pow2_pos k; have := x.isLt; omega
    have hdiv : (⟨(flipIdx (k + 1) x).val / 2, by have := (flipIdx (k + 1) x).isLt; have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) =
                flipIdx k ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩ := by
      apply Fin.ext; dsimp [flipIdx]; have := pow2_succ_eq k; have := pow2_pos k; have := x.isLt; omega
    simp only [hneq, ↓reduceIte]
    rw [hdiv, ih]
    have e : q ^ (k + 1) = q ^ k * q := by grind
    rw [e]; grind

theorem z2Ker_le_pow_p (L : Nat) {p q : F} (hq : (0 : F) < q) (hqp : q ≤ p) (x y : Fin (2 ^ L)) :
    z2Ker L p q x y ≤ p ^ L := by
  induction L with
  | zero =>
    simp only [z2Ker]
    have e : p ^ 0 = (1 : F) := by grind
    rw [e]; exact le_refl_f 1
  | succ k ih =>
    simp only [z2Ker]
    have hp : (0 : F) < p := lt_of_lt_of_le_f hq hqp
    have h1 : (if x.val % 2 = y.val % 2 then p else q) ≤ p := by
      split
      · exact le_refl_f p
      · exact hqp
    have h2 := ih ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩
                  ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq k; omega⟩
    have h2_nn : (0 : F) ≤ z2Ker k p q ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩
                                       ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq k; omega⟩ :=
      le_of_lt_f (z2Ker_pos k hp hq _ _)
    have hm := mul_le_mul_f h1 h2 h2_nn (le_of_lt_f hp)
    have e : p * p ^ k = p ^ (k + 1) := by grind
    rw [e] at hm; exact hm

/-- **Theorem 29 (`walsh_eigen_z2Ker`)**: Exact Walsh-Hadamard eigen-equation for `J_{L,p,q}`
    at EVERY spatial extent `L >= 0` and every character `S`. -/
theorem walsh_eigen_z2Ker (L : Nat) (p q : F) (S : Fin (2 ^ L)) :
    matVec (z2Ker L p q) (walsh L S) = fun x => walshEval L p q S * walsh L S x := by
  induction L with
  | zero =>
    funext x
    unfold matVec z2Ker walsh walshEval popcount
    change (0 : F) + 1 * 1 = (p + q) ^ 0 * (p - q) ^ 0 * 1
    grind
  | succ k ih =>
    funext x
    unfold matVec
    rw [finSum_pow2_succ k]
    let S' : Fin (2 ^ k) := ⟨S.val / 2, by have := S.isLt; have := pow2_succ_eq k; omega⟩
    let x' : Fin (2 ^ k) := ⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩
    have hpc_le := popcount_le k S'
    have hterm : ∀ y' : Fin (2 ^ k),
        z2Ker (k + 1) p q x ⟨2 * y'.val, by have := y'.isLt; have := pow2_succ_eq k; omega⟩ *
          walsh (k + 1) S ⟨2 * y'.val, by have := y'.isLt; have := pow2_succ_eq k; omega⟩ +
        z2Ker (k + 1) p q x ⟨2 * y'.val + 1, by have := y'.isLt; have := pow2_succ_eq k; omega⟩ *
          walsh (k + 1) S ⟨2 * y'.val + 1, by have := y'.isLt; have := pow2_succ_eq k; omega⟩ =
        ((if S.val % 2 = 0 then p + q else p - q) *
         (if S.val % 2 = 1 ∧ x.val % 2 = 1 then (-1 : F) else 1)) *
        (z2Ker k p q x' y' * walsh k S' y') := by
      intro y'
      have hy' := y'.isLt
      simp only [z2Ker, walsh]
      have hd0 : (⟨(2 * y'.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = y' :=
        Fin.ext (by dsimp; omega)
      have hd1 : (⟨(2 * y'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = y' :=
        Fin.ext (by dsimp; omega)
      have hm0 : (2 * y'.val) % 2 = 0 := by omega
      have hm1 : (2 * y'.val + 1) % 2 = 1 := by omega
      rw [hd0, hd1]
      change ((if x.val % 2 = (2 * y'.val) % 2 then p else q) * z2Ker k p q x' y') *
             ((if S.val % 2 = 1 ∧ (2 * y'.val) % 2 = 1 then -1 else 1) * walsh k S' y') +
             ((if x.val % 2 = (2 * y'.val + 1) % 2 then p else q) * z2Ker k p q x' y') *
             ((if S.val % 2 = 1 ∧ (2 * y'.val + 1) % 2 = 1 then -1 else 1) * walsh k S' y') = _
      rw [hm0, hm1]
      by_cases hS : S.val % 2 = 0 <;> by_cases hx : x.val % 2 = 0
      · simp only [hS, hx, false_and, Nat.zero_ne_one, ↓reduceIte]; grind
      · have hx1 : x.val % 2 = 1 := by omega
        simp only [hS, hx1, Nat.one_ne_zero, Nat.zero_ne_one, false_and, ↓reduceIte]; grind
      · have hS1 : S.val % 2 = 1 := by omega
        simp only [hx, hS1, and_false, and_true, Nat.zero_ne_one, ↓reduceIte]; grind
      · have hS1 : S.val % 2 = 1 := by omega
        have hx1 : x.val % 2 = 1 := by omega
        simp only [hx1, hS1, and_false, and_true, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]; grind
    rw [finSum_congr hterm, finSum_mul_left]
    have hih := congrFun (ih S') x'
    unfold matVec at hih
    rw [hih]
    have hval_S : walsh (F := F) (k + 1) S x =
                  (if S.val % 2 = 1 ∧ x.val % 2 = 1 then (-1 : F) else 1) * walsh (F := F) k S' x' := rfl
    have hev_S : walshEval (k + 1) p q S =
                 (p + q) ^ (k + 1 - (S.val % 2 + popcount k S')) * (p - q) ^ (S.val % 2 + popcount k S') := rfl
    have hev_S' : walshEval k p q S' = (p + q) ^ (k - popcount k S') * (p - q) ^ popcount k S' := rfl
    rw [hval_S, hev_S, hev_S']
    by_cases hS : S.val % 2 = 0
    · simp only [hS, ↓reduceIte]
      have e1 : k + 1 - (0 + popcount k S') = (k - popcount k S') + 1 := by omega
      have e2 : 0 + popcount k S' = popcount k S' := by omega
      rw [e1, e2]
      have ep : (p + q) ^ ((k - popcount k S') + 1) = (p + q) ^ (k - popcount k S') * (p + q) := by grind
      rw [ep]; grind
    · have hS1 : S.val % 2 = 1 := by omega
      simp only [hS1, Nat.one_ne_zero, ↓reduceIte]
      have e1 : k + 1 - (1 + popcount k S') = k - popcount k S' := by omega
      have e2 : 1 + popcount k S' = popcount k S' + 1 := by omega
      rw [e1, e2]
      have ep : (p - q) ^ (popcount k S' + 1) = (p - q) ^ popcount k S' * (p - q) := by grind
      rw [ep]; grind

private theorem walsh_inner_even (k : Nat) (S' : Fin (2 ^ k)) (u : Fin (2 ^ (k + 1)) → F) :
    inner (walsh (k + 1) ⟨2 * S'.val, by have := S'.isLt; have := pow2_succ_eq k; omega⟩) u =
    inner (walsh k S') (fun i => u ⟨2 * i.val, by have := i.isLt; have := pow2_succ_eq k; omega⟩ +
                                 u ⟨2 * i.val + 1, by have := i.isLt; have := pow2_succ_eq k; omega⟩) := by
  unfold inner; rw [finSum_pow2_succ k]
  apply finSum_congr; intro i
  have hS' := S'.isLt; have hi' := i.isLt
  simp only [walsh]
  have hS0 : (2 * S'.val) % 2 = 0 := by omega
  have hSdiv : (⟨(2 * S'.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = S' := Fin.ext (by dsimp; omega)
  have hi0 : (⟨(2 * i.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = i := Fin.ext (by dsimp; omega)
  have hi1 : (⟨(2 * i.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = i := Fin.ext (by dsimp; omega)
  rw [hSdiv, hi0, hi1, hS0]
  simp only [Nat.zero_ne_one, false_and, ↓reduceIte]; grind

private theorem walsh_inner_odd (k : Nat) (S' : Fin (2 ^ k)) (u : Fin (2 ^ (k + 1)) → F) :
    inner (walsh (k + 1) ⟨2 * S'.val + 1, by have := S'.isLt; have := pow2_succ_eq k; omega⟩) u =
    inner (walsh k S') (fun i => u ⟨2 * i.val, by have := i.isLt; have := pow2_succ_eq k; omega⟩ -
                                 u ⟨2 * i.val + 1, by have := i.isLt; have := pow2_succ_eq k; omega⟩) := by
  unfold inner; rw [finSum_pow2_succ k]
  apply finSum_congr; intro i
  have hS' := S'.isLt; have hi' := i.isLt
  simp only [walsh]
  have hS1 : (2 * S'.val + 1) % 2 = 1 := by omega
  have hSdiv : (⟨(2 * S'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = S' := Fin.ext (by dsimp; omega)
  have hi0 : (⟨(2 * i.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = i := Fin.ext (by dsimp; omega)
  have hi1 : (⟨(2 * i.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = i := Fin.ext (by dsimp; omega)
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
  rw [hSdiv, hi0, hi1, hS1, hm0, hm1]
  simp only [Nat.zero_ne_one, and_false, and_true, ↓reduceIte]; grind

private theorem walshEval_even (k : Nat) (p q : F) (S' : Fin (2 ^ k)) :
    walshEval (k + 1) p q ⟨2 * S'.val, by have := S'.isLt; have := pow2_succ_eq k; omega⟩ =
    (p + q) * walshEval k p q S' := by
  have hS' := S'.isLt
  have hS0 : (2 * S'.val) % 2 = 0 := by omega
  have hSdiv : (⟨(2 * S'.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = S' := Fin.ext (by dsimp; omega)
  have hpc : popcount (k + 1) ⟨2 * S'.val, by have := pow2_succ_eq k; omega⟩ = popcount k S' := by
    change (2 * S'.val) % 2 + popcount k ⟨(2 * S'.val) / 2, by have := pow2_succ_eq k; omega⟩ = popcount k S'
    rw [hS0, hSdiv]; omega
  unfold walshEval
  rw [hpc]
  have hle := popcount_le k S'
  have e1 : k + 1 - popcount k S' = (k - popcount k S') + 1 := by omega
  rw [e1]
  have ep : (p + q) ^ ((k - popcount k S') + 1) = (p + q) ^ (k - popcount k S') * (p + q) := by grind
  rw [ep]; grind

private theorem walshEval_odd (k : Nat) (p q : F) (S' : Fin (2 ^ k)) :
    walshEval (k + 1) p q ⟨2 * S'.val + 1, by have := S'.isLt; have := pow2_succ_eq k; omega⟩ =
    (p - q) * walshEval k p q S' := by
  have hS' := S'.isLt
  have hS1 : (2 * S'.val + 1) % 2 = 1 := by omega
  have hSdiv : (⟨(2 * S'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = S' := Fin.ext (by dsimp; omega)
  have hpc : popcount (k + 1) ⟨2 * S'.val + 1, by have := pow2_succ_eq k; omega⟩ = popcount k S' + 1 := by
    change (2 * S'.val + 1) % 2 + popcount k ⟨(2 * S'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ = popcount k S' + 1
    rw [hS1, hSdiv]; omega
  unfold walshEval
  rw [hpc]
  have hle := popcount_le k S'
  have e1 : k + 1 - (popcount k S' + 1) = k - popcount k S' := by omega
  rw [e1]
  have ep : (p - q) ^ (popcount k S' + 1) = (p - q) ^ popcount k S' * (p - q) := by grind
  rw [ep]; grind

/-- Exact Walsh-Hadamard quadratic-form diagonalization for `J_{L,p,q}`. -/
theorem walsh_quadForm_diag (L : Nat) (p q : F) (u : Fin (2 ^ L) → F) :
    (2 : F) ^ L * inner u (matVec (z2Ker L p q) u) =
    finSum (2 ^ L) (fun S => walshEval L p q S * (inner (walsh L S) u * inner (walsh L S) u)) := by
  induction L with
  | zero =>
    unfold inner matVec z2Ker walsh walshEval popcount
    change (2 : F) ^ 0 * (0 + u ⟨0, by omega⟩ * (0 + 1 * u ⟨0, by omega⟩)) =
           0 + (p + q) ^ 0 * (p - q) ^ 0 * ((0 + 1 * u ⟨0, by omega⟩) * (0 + 1 * u ⟨0, by omega⟩))
    grind
  | succ k ih =>
    let u0 : Fin (2 ^ k) → F := fun i => u ⟨2 * i.val, by have := i.isLt; have := pow2_succ_eq k; omega⟩
    let u1 : Fin (2 ^ k) → F := fun i => u ⟨2 * i.val + 1, by have := i.isLt; have := pow2_succ_eq k; omega⟩
    let up : Fin (2 ^ k) → F := fun i => u0 i + u1 i
    let um : Fin (2 ^ k) → F := fun i => u0 i - u1 i
    have hlhs : (2 : F) * inner u (matVec (z2Ker (k + 1) p q) u) =
                (p + q) * inner up (matVec (z2Ker k p q) up) +
                (p - q) * inner um (matVec (z2Ker k p q) um) := by
      have hL : inner u (matVec (z2Ker (k + 1) p q) u) =
                finSum (2 ^ k) (fun x' => finSum (2 ^ k) (fun y' =>
                  z2Ker k p q x' y' * (p * (u0 x' * u0 y' + u1 x' * u1 y') +
                                       q * (u0 x' * u1 y' + u1 x' * u0 y')))) := by
        unfold inner matVec
        rw [finSum_pow2_succ k]
        apply finSum_congr; intro x'
        rw [finSum_pow2_succ k, finSum_pow2_succ k, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro y'
        have hx' := x'.isLt; have hy' := y'.isLt
        simp only [z2Ker]
        have hx0 : (⟨(2 * x'.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = x' := Fin.ext (by dsimp; omega)
        have hx1 : (⟨(2 * x'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = x' := Fin.ext (by dsimp; omega)
        have hy0 : (⟨(2 * y'.val) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = y' := Fin.ext (by dsimp; omega)
        have hy1 : (⟨(2 * y'.val + 1) / 2, by have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) = y' := Fin.ext (by dsimp; omega)
        have hmx0 : (2 * x'.val) % 2 = 0 := by omega
        have hmx1 : (2 * x'.val + 1) % 2 = 1 := by omega
        have hmy0 : (2 * y'.val) % 2 = 0 := by omega
        have hmy1 : (2 * y'.val + 1) % 2 = 1 := by omega
        rw [hx0, hx1, hy0, hy1, hmx0, hmx1, hmy0, hmy1]
        simp only [Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]
        dsimp [u0, u1]; grind
      have hR : (p + q) * inner up (matVec (z2Ker k p q) up) +
                (p - q) * inner um (matVec (z2Ker k p q) um) =
                finSum (2 ^ k) (fun x' => finSum (2 ^ k) (fun y' =>
                  (2 : F) * (z2Ker k p q x' y' * (p * (u0 x' * u0 y' + u1 x' * u1 y') +
                                                  q * (u0 x' * u1 y' + u1 x' * u0 y'))))) := by
        unfold inner matVec
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro x'
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro y'
        dsimp [up, um]; grind
      rw [hL, hR, ← finSum_mul_left]
      apply finSum_congr; intro x'
      rw [← finSum_mul_left]
    have hrhs : finSum (2 ^ (k + 1)) (fun S => walshEval (k + 1) p q S * (inner (walsh (k + 1) S) u * inner (walsh (k + 1) S) u)) =
                (p + q) * finSum (2 ^ k) (fun S' => walshEval k p q S' * (inner (walsh k S') up * inner (walsh k S') up)) +
                (p - q) * finSum (2 ^ k) (fun S' => walshEval k p q S' * (inner (walsh k S') um * inner (walsh k S') um)) := by
      rw [finSum_pow2_succ k, finSum_add, ← finSum_mul_left, ← finSum_mul_left]
      congr 1
      · apply finSum_congr; intro S'
        rw [walshEval_even, walsh_inner_even]; dsimp [up, u0, u1]; grind
      · apply finSum_congr; intro S'
        rw [walshEval_odd, walsh_inner_odd]; dsimp [um, u0, u1]; grind
    rw [hrhs, ← ih up, ← ih um]
    have e2 : (2 : F) ^ (k + 1) * inner u (matVec (z2Ker (k + 1) p q) u) =
              (2 : F) ^ k * ((2 : F) * inner u (matVec (z2Ker (k + 1) p q) u)) := by
      have ep : (2 : F) ^ (k + 1) = (2 : F) ^ k * 2 := by grind
      rw [ep]; grind
    rw [e2, hlhs]; grind

/-- Exact Walsh-Hadamard Parseval identity: `2^L * ||u||^2 = Σ_S <χ_S, u>^2`. -/
theorem walsh_parseval (L : Nat) (u : Fin (2 ^ L) → F) :
    (2 : F) ^ L * normSq u = finSum (2 ^ L) (fun S => inner (walsh L S) u * inner (walsh L S) u) := by
  have h := walsh_quadForm_diag L 1 0 u
  have hJ : z2Ker L (1 : F) 0 = fun x y => if x = y then 1 else 0 := by
    clear h u
    induction L with
    | zero =>
      funext x y
      have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      simp only [z2Ker, hxy, ↓reduceIte]
    | succ k ih =>
      funext x y
      simp only [z2Ker]
      rw [ih]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]; grind
      · simp only [hxy, ↓reduceIte]
        by_cases hmod : x.val % 2 = y.val % 2
        · have hdiv : (⟨x.val / 2, by have := x.isLt; have := pow2_succ_eq k; omega⟩ : Fin (2 ^ k)) ≠
                      ⟨y.val / 2, by have := y.isLt; have := pow2_succ_eq k; omega⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp at hv
            exact hxy (Fin.ext (by omega))
          simp only [hmod, hdiv, ↓reduceIte]; grind
        · simp only [hmod, ↓reduceIte]; grind
  have hmv : matVec (z2Ker L (1 : F) 0) u = u := by
    rw [hJ]; funext x; unfold matVec
    have hc : finSum (2 ^ L) (fun y => (if x = y then (1 : F) else 0) * u y) =
              finSum (2 ^ L) (fun y => if y = x then u x else 0) := by
      apply finSum_congr; intro y
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte]; grind
      · have hy' : x ≠ y := fun hc => hy hc.symm
        simp only [hy, hy', ↓reduceIte]; grind
    rw [hc, finSum_single]
  have hev : ∀ S : Fin (2 ^ L), walshEval L (1 : F) 0 S = 1 := by
    intro S; unfold walshEval
    have e1 : (1 : F) + 0 = 1 := by grind
    have e2 : (1 : F) - 0 = 1 := by grind
    rw [e1, e2, one_pow_f, one_pow_f]; grind
  rw [hmv] at h
  change (2 : F) ^ L * normSq u = _ at h
  rw [h]
  apply finSum_congr; intro S
  rw [hev S]; grind

/-- **Theorem 30 (`z2Ker_posdef_all_L`)**: For EVERY `L >= 0` and every `p > q > 0`, `J_{L,p,q}`
    is strictly positive definite: `<u, J_{L,p,q} u> >= (p - q)^L * ||u||^2`. -/
theorem z2Ker_posdef_all_L (L : Nat) {p q : F} (hq : (0 : F) < q) (hqp : q < p)
    (u : Fin (2 ^ L) → F) :
    (p - q) ^ L * normSq u ≤ inner u (matVec (z2Ker L p q) u) := by
  have h2L : (0 : F) < (2 : F) ^ L := pow_pos_f two_pos_f L
  have hpmq : (0 : F) < p - q := sub_pos_of_lt_f hqp
  have hle_pq : p - q ≤ p + q := by
    apply le_of_sub_nonneg_f
    have e : (p + q) - (p - q) = 2 * q := by grind
    rw [e]; exact le_of_lt_f (OrdField.mul_pos two_pos_f hq)
  have hev_ge : ∀ S : Fin (2 ^ L), (p - q) ^ L ≤ walshEval L p q S := by
    intro S; unfold walshEval
    have hpc := popcount_le L S
    have h1 : (p - q) ^ (L - popcount L S) ≤ (p + q) ^ (L - popcount L S) :=
      pow_le_pow_f (le_of_lt_f hpmq) hle_pq _
    have hm := mul_le_mul_of_nonneg_right_f h1 (le_of_lt_f (pow_pos_f hpmq (popcount L S)))
    have hpow_add : ∀ a b : Nat, (p - q) ^ (a + b) = (p - q) ^ a * (p - q) ^ b := by
      intro a b
      induction b with
      | zero => grind
      | succ k ih =>
        have e1 : a + (k + 1) = (a + k) + 1 := by omega
        rw [e1]
        have e2 : (p - q) ^ ((a + k) + 1) = (p - q) ^ (a + k) * (p - q) := by grind
        have e3 : (p - q) ^ (k + 1) = (p - q) ^ k * (p - q) := by grind
        rw [e2, e3, ih]; grind
    have eL : (L - popcount L S) + popcount L S = L := by omega
    rw [← hpow_add, eL] at hm; exact hm
  have hmul : (2 : F) ^ L * ((p - q) ^ L * normSq u) ≤ (2 : F) ^ L * inner u (matVec (z2Ker L p q) u) := by
    rw [walsh_quadForm_diag]
    have e : (2 : F) ^ L * ((p - q) ^ L * normSq u) = (p - q) ^ L * ((2 : F) ^ L * normSq u) := by grind
    rw [e, walsh_parseval, ← finSum_mul_left]
    apply finSum_le; intro S
    exact mul_le_mul_of_nonneg_right_f (hev_ge S) (sq_nonneg_f _)
  have hmul' : ((p - q) ^ L * normSq u) * (2 : F) ^ L ≤ inner u (matVec (z2Ker L p q) u) * (2 : F) ^ L := by
    have e1 : ((p - q) ^ L * normSq u) * (2 : F) ^ L = (2 : F) ^ L * ((p - q) ^ L * normSq u) := by grind
    have e2 : inner u (matVec (z2Ker L p q) u) * (2 : F) ^ L = (2 : F) ^ L * inner u (matVec (z2Ker L p q) u) := by grind
    rw [e1, e2]; exact hmul
  exact le_of_mul_le_mul_pos_right_f hmul' h2L

/-- **Theorem 31 (`coupled_K_posdef_all_L` & `coupled_K_evals_pos`)**: For EVERY `L >= 0`, `p > q > 0`,
    and arbitrary strictly positive spatial dressing `s > 0`, the coupled transfer operator
    `K = D_s J_{L,p,q} D_s` is strictly positive definite, and EVERY eigenvalue `mu` is strictly positive! -/
theorem coupled_K_posdef_all_L (L : Nat) {p q : F} (hq : (0 : F) < q) (hqp : q < p)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    {u : Fin (2 ^ L) → F} (hu : (0 : F) < normSq u) :
    (0 : F) < inner u (matVec (symKernel (z2Ker L p q) s) u) := by
  have hcong : inner u (matVec (symKernel (z2Ker L p q) s) u) =
               inner (dress s u) (matVec (z2Ker L p q) (dress s u)) := by
    unfold inner matVec symKernel dress
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro y; grind
  rw [hcong]
  have hsu_pos : (0 : F) < normSq (dress s u) := by
    have hne : ∃ x, u x ≠ 0 := Classical.byContradiction fun h => by
      have hall : ∀ x, u x = 0 := fun x => Classical.byContradiction fun hnx => h ⟨x, hnx⟩
      exact ne_of_gt_f hu ((normSq_eq_zero_iff u).mpr hall)
    obtain ⟨x0, hx0⟩ := hne
    have hne_su : dress s u x0 ≠ 0 := by
      unfold dress; intro h0
      have hsne : s x0 ≠ 0 := ne_of_gt_f (hs x0)
      have := congrArg (fun t => (s x0)⁻¹ * t) h0
      exact hx0 (by grind)
    exact normSq_pos_of_exists_ne_zero x0 hne_su
  have hlo := z2Ker_posdef_all_L L hq hqp (dress s u)
  exact lt_of_lt_of_le_f (OrdField.mul_pos (pow_pos_f (sub_pos_of_lt_f hqp) L) hsu_pos) hlo

theorem coupled_K_evals_pos (L : Nat) {p q : F} (hq : (0 : F) < q) (hqp : q < p)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    (S : OrthogonalSpectralData (2 ^ L) (symKernel (z2Ker L p q) s)) (j : Fin (2 ^ L)) :
    (0 : F) < S.evals j := by
  have hpos := coupled_K_posdef_all_L L hq hqp hs (S.evecs_normSq_pos j)
  rw [S.evecs_eigen j, inner_smul_right] at hpos
  change (0 : F) < S.evals j * normSq (S.evecs j) at hpos
  have hmul : (0 : F) * normSq (S.evecs j) < S.evals j * normSq (S.evecs j) := by
    have e : (0 : F) * normSq (S.evecs j) = 0 := by grind
    rw [e]; exact hpos
  exact lt_of_mul_lt_mul_pos_right_f hmul (S.evecs_normSq_pos j)

/-- **Theorem 32 (`coupled_zero_threshold_decay`)**: On the coupled Z_2^L slice with `p > q > 0`,
    zero-threshold (`N_0 = 0`) unconditional connected-covariance decay holds for ALL `N >= 0`,
    ALL `L >= 0`, and ALL positive weights `s > 0`. -/
theorem coupled_zero_threshold_decay (L : Nat) {p q : F} (hq : (0 : F) < q) (hqp : q < p)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    (S : OrthogonalSpectralData (2 ^ L) (symKernel (z2Ker L p q) s))
    (N : Nat) (a : Fin (2 ^ L) → F) :
    absF (OrthogonalSpectralData.connectedCov (symKernel (z2Ker L p q) s) N s a a) ≤
    (normSq (S.centeredObs s a) * normSq s / (S.perronOverlapSq s * S.perronOverlapSq s)) *
      (S.specRatio ^ N) :=
  S.connectedCov_diag_psd_all_N (fun j => le_of_lt_f (coupled_K_evals_pos L hq hqp hs S j)) hs N a

/-- **Theorem 33 (`decoupled_fluct_bound_uniform`)**: Uniform-in-`L` decoupled fluctuation bound:
    for EVERY `L >= 1`, `p > q > 0`, and every `y ⊥ 1`,
    `<y, J_{L,p,q} y> <= (p + q)^(L-1) * (p - q) * ||y||^2`, so `specRatio(J_{L,p,q}) <= (p-q)/(p+q)`
    uniformly in `L`! -/
theorem decoupled_fluct_bound_uniform {L : Nat} (hL : 1 ≤ L) {p q : F} (hq : (0 : F) < q) (hqp : q < p)
    {y : Fin (2 ^ L) → F} (hperp : inner (constOne (2 ^ L)) y = 0) :
    inner y (matVec (z2Ker L p q) y) ≤ (p + q) ^ (L - 1) * (p - q) * normSq y := by
  have h2L : (0 : F) < (2 : F) ^ L := pow_pos_f two_pos_f L
  have hpmq : (0 : F) < p - q := sub_pos_of_lt_f hqp
  have hppq : (0 : F) < p + q := add_pos_f (OrdField.lt_trans hq hqp) hq
  have hle_pq : p - q ≤ p + q := by
    apply le_of_sub_nonneg_f
    have e : (p + q) - (p - q) = 2 * q := by grind
    rw [e]; exact le_of_lt_f (OrdField.mul_pos two_pos_f hq)
  have hmul : (2 : F) ^ L * inner y (matVec (z2Ker L p q) y) ≤
              (2 : F) ^ L * ((p + q) ^ (L - 1) * (p - q) * normSq y) := by
    rw [walsh_quadForm_diag]
    have e : (2 : F) ^ L * ((p + q) ^ (L - 1) * (p - q) * normSq y) =
             ((p + q) ^ (L - 1) * (p - q)) * ((2 : F) ^ L * normSq y) := by grind
    rw [e, walsh_parseval, ← finSum_mul_left]
    apply finSum_le; intro S
    by_cases hS0 : S.val = 0
    · have hSeq : S = ⟨0, pow2_pos L⟩ := Fin.ext hS0
      have hin0 : inner (walsh L S) y = 0 := by
        rw [hSeq, walsh_zero]; exact hperp
      rw [hin0]
      have e1 : walshEval L p q S * ((0 : F) * 0) = 0 := by grind
      have e2 : (p + q) ^ (L - 1) * (p - q) * ((0 : F) * 0) = 0 := by grind
      rw [e1, e2]; exact le_refl_f 0
    · have hpc_pos : 1 ≤ popcount L S := by
        have hnz : popcount L S ≠ 0 := fun hz => hS0 ((popcount_eq_zero_iff L S).mp hz)
        omega
      have hpc_le := popcount_le L S
      have hev_le : walshEval L p q S ≤ (p + q) ^ (L - 1) * (p - q) := by
        unfold walshEval
        have hpow_add : ∀ (a : F) (m n : Nat), a ^ (m + n) = a ^ m * a ^ n := by
          intro a m n
          induction n with
          | zero => grind
          | succ j ihj =>
            have e1 : m + (j + 1) = (m + j) + 1 := by omega
            rw [e1]
            have e2 : a ^ ((m + j) + 1) = a ^ (m + j) * a := by grind
            have e3 : a ^ (j + 1) = a ^ j * a := by grind
            rw [e2, e3, ihj]; grind
        have e_pc : popcount L S = (popcount L S - 1) + 1 := by omega
        have e_L1 : L - 1 = (L - popcount L S) + (popcount L S - 1) := by omega
        have h1 : (p - q) ^ (popcount L S - 1) ≤ (p + q) ^ (popcount L S - 1) :=
          pow_le_pow_f (le_of_lt_f hpmq) hle_pq _
        have h2 := mul_le_mul_of_nonneg_left_f h1 (le_of_lt_f (pow_pos_f hppq (L - popcount L S)))
        have h3 := mul_le_mul_of_nonneg_right_f h2 (le_of_lt_f hpmq)
        have hL_split : (p + q) ^ (L - 1) = (p + q) ^ (L - popcount L S) * (p + q) ^ (popcount L S - 1) := by
          conv => lhs; rw [e_L1]
          exact hpow_add (p + q) (L - popcount L S) (popcount L S - 1)
        have hpc_split : (p - q) ^ popcount L S = (p - q) ^ (popcount L S - 1) * (p - q) := by
          conv => lhs; rw [e_pc]
          have := hpow_add (p - q) (popcount L S - 1) 1
          have e1 : (p - q) ^ 1 = p - q := by grind
          rw [this, e1]
        rw [hL_split, hpc_split]
        have e_lhs : (p + q) ^ (L - popcount L S) * ((p - q) ^ (popcount L S - 1) * (p - q)) =
                     (p + q) ^ (L - popcount L S) * (p - q) ^ (popcount L S - 1) * (p - q) := by grind
        rw [e_lhs]; exact h3
      exact mul_le_mul_of_nonneg_right_f hev_le (sq_nonneg_f _)
  have hmul' : inner y (matVec (z2Ker L p q) y) * (2 : F) ^ L ≤
               ((p + q) ^ (L - 1) * (p - q) * normSq y) * (2 : F) ^ L := by
    have e1 : inner y (matVec (z2Ker L p q) y) * (2 : F) ^ L = (2 : F) ^ L * inner y (matVec (z2Ker L p q) y) := by grind
    have e2 : ((p + q) ^ (L - 1) * (p - q) * normSq y) * (2 : F) ^ L = (2 : F) ^ L * ((p + q) ^ (L - 1) * (p - q) * normSq y) := by grind
    rw [e1, e2]; exact hmul
  exact le_of_mul_le_mul_pos_right_f hmul' h2L

/-! ### Z_2 Spin-Flip Parity Symmetry, Vacuum Evenness, & Parity-Dirichlet Lower Bound -/

/-- **Theorem 34 (`perron_even_under_flip`)**: Whenever the spatial dressing `s` is spin-flip
    invariant (`s (flipIdx L x) = s x`), the Perron vacuum `v` is strictly even: `v (flipIdx L x) = v x`. -/
theorem perron_even_under_flip (L : Nat) {p q : F} (hp : (0 : F) < p) (hq : (0 : F) < q)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    (hs_even : ∀ x, s (flipIdx L x) = s x)
    {v : Fin (2 ^ L) → F} {lam : F}
    (hv : ∀ x, (0 : F) < v x)
    (hPv : matVec (symKernel (z2Ker L p q) s) v = fun x => lam * v x) :
    ∀ x, v (flipIdx L x) = v x := by
  let K := symKernel (z2Ker L p q) s
  have hKpos : ∀ x y, (0 : F) < K x y := fun x y =>
    OrdField.mul_pos (OrdField.mul_pos (hs x) (z2Ker_pos L hp hq x y)) (hs y)
  have hKflip : ∀ x y, K (flipIdx L x) (flipIdx L y) = K x y := fun x y => by
    unfold K symKernel; rw [hs_even x, hs_even y, z2Ker_flip_invar]
  let vf : Fin (2 ^ L) → F := fun x => v (flipIdx L x)
  have hvf_eig : matVec K vf = fun x => lam * vf x := by
    funext x; unfold matVec vf
    calc finSum (2 ^ L) (fun y => K x y * v (flipIdx L y))
        = finSum (2 ^ L) (fun y => K x (flipIdx L y) * v (flipIdx L (flipIdx L y))) :=
            (finSum_invol (flipIdx L) (flipIdx_invol L) _).symm
      _ = finSum (2 ^ L) (fun y => K (flipIdx L x) y * v y) := by
            apply finSum_congr; intro y
            rw [flipIdx_invol, ← hKflip x (flipIdx L y), flipIdx_invol]
      _ = lam * v (flipIdx L x) := congrFun hPv (flipIdx L x)
  have hlam_pos : (0 : F) < lam := perron_eigval_pos (pow2_pos L) hKpos hv hPv
  have hne : ∃ x, vf x ≠ 0 := ⟨⟨0, pow2_pos L⟩, ne_of_gt_f (hv _)⟩
  obtain ⟨_, α, _, hα⟩ := perron_strict_and_simple hKpos hv hPv hne hvf_eig
    (absF_of_nonneg (le_of_lt_f hlam_pos))
  let x0 : Fin (2 ^ L) := ⟨0, pow2_pos L⟩
  have h1 := hα x0
  have h2 := hα (flipIdx L x0)
  dsimp [vf] at h1 h2
  rw [flipIdx_invol] at h2
  have hsq : α * α = 1 := by
    have hmul : v x0 = (α * α) * v x0 := by rw [h2, h1]; grind
    have hvne : v x0 ≠ 0 := ne_of_gt_f (hv x0)
    have := congrArg (fun t => t * (v x0)⁻¹) hmul
    grind
  have hα_pos : (0 : F) < α := by
    have hmul : (0 : F) * v x0 < α * v x0 := by
      have e : (0 : F) * v x0 = 0 := by grind
      rw [e, ← h1]; exact hv (flipIdx L x0)
    exact lt_of_mul_lt_mul_pos_right_f hmul (hv x0)
  have hα_eq1 : α = 1 := by
    have hfact : (α - 1) * (α + 1) = 0 := by grind
    have hpos : (0 : F) < α + 1 := add_pos_f hα_pos OrdField.zero_lt_one
    have hne' : α + 1 ≠ 0 := ne_of_gt_f hpos
    have := congrArg (fun t => t * (α + 1)⁻¹) hfact
    grind
  intro x
  have hx := hα x; dsimp [vf] at hx; rw [hx, hα_eq1]; grind

/-- **Theorem 35 (`odd_observable_perp_perron`)**: Every odd observable `A(flip x) = -A(x)`
    automatically yields a fluctuation vector `dress s A ⊥ v` WITHOUT knowing `v`! -/
theorem odd_observable_perp_perron (L : Nat) {s v A : Fin (2 ^ L) → F}
    (hs_even : ∀ x, s (flipIdx L x) = s x)
    (hv_even : ∀ x, v (flipIdx L x) = v x)
    (hA_odd : ∀ x, A (flipIdx L x) = -A x) :
    inner v (dress s A) = 0 := by
  have hneg : inner v (dress s A) = -inner v (dress s A) := by
    unfold inner dress
    calc finSum (2 ^ L) (fun x => v x * (s x * A x))
        = finSum (2 ^ L) (fun x => v (flipIdx L x) * (s (flipIdx L x) * A (flipIdx L x))) :=
            (finSum_invol (flipIdx L) (flipIdx_invol L) _).symm
      _ = finSum (2 ^ L) (fun x => (-1 : F) * (v x * (s x * A x))) := by
            apply finSum_congr; intro x
            rw [hv_even x, hs_even x, hA_odd x]; grind
      _ = -finSum (2 ^ L) (fun x => v x * (s x * A x)) := by
            rw [finSum_mul_left]; grind
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f (two_pos_f (F := F))
  have h2sum : (2 : F) * inner v (dress s A) = 0 := by grind
  have := congrArg (fun t => (2 : F)⁻¹ * t) h2sum
  grind

/-- **Theorem 36 (`parity_dirichlet_lower_bound`)**: Exact Parity-Dirichlet variational identity
    and lower bound on `specRatio` for ANY odd sign function `η` (`η(x)^2 = 1`, `η(flip x) = -η(x)`). -/
theorem parity_dirichlet_lower_bound (L : Nat) {K : Fin (2 ^ L) → Fin (2 ^ L) → F}
    (S : OrthogonalSpectralData (2 ^ L) K)
    (hv_even : ∀ x, S.v (flipIdx L x) = S.v x)
    (η : Fin (2 ^ L) → F)
    (hη_sq : ∀ x, η x * η x = 1)
    (hη_odd : ∀ x, η (flipIdx L x) = -η x) :
    let u : Fin (2 ^ L) → F := fun x => η x * S.v x
    inner S.v u = 0 ∧
    normSq u = normSq S.v ∧
    S.lam * normSq S.v - inner u (matVec K u) =
      finSum (2 ^ L) (fun x => finSum (2 ^ L) (fun y => K x y * S.v x * S.v y * (1 - η x * η y))) ∧
    (1 : F) - finSum (2 ^ L) (fun x => finSum (2 ^ L) (fun y => K x y * S.v x * S.v y * (1 - η x * η y))) /
              (S.lam * normSq S.v) ≤ S.specRatio := by
  intro u
  have hperp : inner S.v u = 0 := by
    have h := odd_observable_perp_perron L (s := S.v) (v := S.v) (A := η) hv_even hv_even hη_odd
    have hd : inner S.v (dress S.v η) = inner S.v u := by
      unfold inner dress u; apply finSum_congr; intro x; grind
    rw [← hd]; exact h
  have hnorm : normSq u = normSq S.v := by
    unfold normSq inner u
    apply finSum_congr; intro x
    have e : (η x * S.v x) * (η x * S.v x) = (η x * η x) * (S.v x * S.v x) := by grind
    rw [e, hη_sq x]; grind
  have hdir : S.lam * normSq S.v - inner u (matVec K u) =
              finSum (2 ^ L) (fun x => finSum (2 ^ L) (fun y => K x y * S.v x * S.v y * (1 - η x * η y))) := by
    have hlam_eq : S.lam * normSq S.v = inner S.v (matVec K S.v) := by
      rw [S.Perron_eq, inner_smul_right]; rfl
    rw [hlam_eq]
    unfold inner matVec u
    rw [← finSum_sub]
    apply finSum_congr; intro x
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
    apply finSum_congr; intro y; grind
  have hle_gap : inner u (matVec K u) ≤ S.specGap * normSq S.v := by
    have h1 := S.quadForm_fluct_abs_le 1 hperp
    have e1 : S.specGap ^ 1 = S.specGap := by grind
    change absF (inner u (matVec K u)) ≤ S.specGap ^ 1 * normSq u at h1
    rw [e1, hnorm] at h1
    exact le_trans_f (le_absF _) h1
  have hden : (0 : F) < S.lam * normSq S.v := OrdField.mul_pos S.lam_pos S.v_normSq_pos
  have hrat : (1 : F) - finSum (2 ^ L) (fun x => finSum (2 ^ L) (fun y => K x y * S.v x * S.v y * (1 - η x * η y))) /
                        (S.lam * normSq S.v) ≤ S.specRatio := by
    rw [← hdir]
    have hsimp : (1 : F) - (S.lam * normSq S.v - inner u (matVec K u)) / (S.lam * normSq S.v) =
                 inner u (matVec K u) / (S.lam * normSq S.v) := by
      have hne : S.lam * normSq S.v ≠ 0 := ne_of_gt_f hden
      grind
    rw [hsimp]
    have hdiv := div_le_div_of_pos_f hle_gap hden
    have heq : S.specGap * normSq S.v / (S.lam * normSq S.v) = S.specRatio := by
      unfold OrthogonalSpectralData.specRatio
      have hne1 : S.lam ≠ 0 := ne_of_gt_f S.lam_pos
      have hne2 : normSq S.v ≠ 0 := ne_of_gt_f S.v_normSq_pos
      grind
    rw [heq] at hdiv; exact hdiv
  exact ⟨hperp, hnorm, hdir, hrat⟩

/-! ### Frobenius Upper Bound & General-L Strong-Coupling Collapse Lower Bound -/

/-- **Theorem 37 (`frobenius_perron_upper_bound`)**: For `K = D_s J D_s` (`J > 0, s > 0`) with
    Perron pair `(v, lam)`, `lam <= max_x Σ_y J(x,y) * s(y)^2`. -/
theorem frobenius_perron_upper_bound {n : Nat} (hn : 0 < n)
    {J : Fin n → Fin n → F} {s v : Fin n → F} {lam : F}
    (hJpos : ∀ x y, (0 : F) < J x y)
    (hspos : ∀ x, (0 : F) < s x)
    (hvpos : ∀ x, (0 : F) < v x)
    (hPv : matVec (symKernel J s) v = fun x => lam * v x) :
    lam ≤ finMax n (fun x => finSum n (fun y => J x y * (s y * s y))) := by
  obtain ⟨xm, hxm⟩ := fin_exists_max hn (fun x => v x / s x)
  let r := v xm / s xm
  have hEq := congrFun hPv xm
  unfold matVec symKernel at hEq
  have hle : lam * v xm ≤ s xm * r * finSum n (fun y => J xm y * (s y * s y)) := by
    rw [← hEq, ← finSum_mul_left]
    apply finSum_le; intro y
    have hyv : v y ≤ r * s y := (div_le_iff_of_pos_f (hspos y)).mp (hxm y)
    have hcoeff : (0 : F) ≤ s xm * J xm y * s y :=
      le_of_lt_f (OrdField.mul_pos (OrdField.mul_pos (hspos xm) (hJpos xm y)) (hspos y))
    have hm := mul_le_mul_of_nonneg_left_f hyv hcoeff
    have e : s xm * J xm y * s y * (r * s y) = s xm * r * (J xm y * (s y * s y)) := by grind
    rw [e] at hm; exact hm
  have hsr : s xm * r = v xm := by
    dsimp [r]; have hne : s xm ≠ 0 := ne_of_gt_f (hspos xm); grind
  rw [hsr] at hle
  have hle' : lam * v xm ≤ finSum n (fun y => J xm y * (s y * s y)) * v xm := by
    have e : v xm * finSum n (fun y => J xm y * (s y * s y)) =
             finSum n (fun y => J xm y * (s y * s y)) * v xm := by grind
    rw [e] at hle; exact hle
  exact le_trans_f (le_of_mul_le_mul_pos_right_f hle' (hvpos xm))
    (le_finMax (fun x => finSum n (fun y => J x y * (s y * s y))) xm)

private theorem pow_mul_split (a b : F) : ∀ r : Nat, (a * b) ^ r = a ^ r * b ^ r
  | 0 => by grind
  | j + 1 => by
    have ih := pow_mul_split a b j
    have e1 : (a * b) ^ (j + 1) = (a * b) ^ j * (a * b) := by grind
    have e2 : a ^ (j + 1) = a ^ j * a := by grind
    have e3 : b ^ (j + 1) = b ^ j * b := by grind
    rw [e1, e2, e3, ih]; grind

private theorem z2Ker_ground_pair_le {p q : F} (hq : (0 : F) < q) (hqp : q < p) :
    ∀ (m : Nat) (z : Fin (2 ^ m)),
      z2Ker m p q z ⟨0, pow2_pos m⟩ + z2Ker m p q z (flipIdx m ⟨0, pow2_pos m⟩) ≤ p ^ m + q ^ m := by
  have hp : (0 : F) < p := OrdField.lt_trans hq hqp
  have hprod : ∀ (r : Nat) (w : Fin (2 ^ r)),
      z2Ker r p q w ⟨0, pow2_pos r⟩ * z2Ker r p q w (flipIdx r ⟨0, pow2_pos r⟩) = (p * q) ^ r := by
    intro r
    induction r with
    | zero => intro w; simp only [z2Ker]; grind
    | succ j ihj =>
      intro w; simp only [z2Ker]
      have hwlt := w.isLt
      have h0m : (0 : Nat) % 2 = 0 := rfl
      have h1m : (flipIdx (j + 1) ⟨0, pow2_pos (j + 1)⟩).val % 2 = 1 := by
        dsimp [flipIdx]; have := pow2_succ_eq j; have := pow2_pos j; omega
      have h0d : (⟨0 / 2, by have := pow2_succ_eq j; omega⟩ : Fin (2 ^ j)) = ⟨0, pow2_pos j⟩ := rfl
      have h1d : (⟨(flipIdx (j + 1) ⟨0, pow2_pos (j + 1)⟩).val / 2, by have := (flipIdx (j + 1) ⟨0, pow2_pos (j + 1)⟩).isLt; have := pow2_succ_eq j; omega⟩ : Fin (2 ^ j)) =
                 flipIdx j ⟨0, pow2_pos j⟩ := by
        apply Fin.ext; dsimp [flipIdx]; have := pow2_succ_eq j; have := pow2_pos j; omega
      rw [h0m, h1m, h0d, h1d]
      have hr := ihj ⟨w.val / 2, by have := pow2_succ_eq j; omega⟩
      have ep : (p * q) ^ (j + 1) = (p * q) ^ j * (p * q) := by grind
      rw [ep, ← hr]
      by_cases hw : w.val % 2 = 0
      · simp only [hw, Nat.zero_ne_one, ↓reduceIte]; grind
      · have hw1 : w.val % 2 = 1 := by omega
        simp only [hw1, Nat.one_ne_zero, ↓reduceIte]; grind
  have hlo_q : ∀ (r : Nat) (w : Fin (2 ^ r)), q ^ r ≤ z2Ker r p q w ⟨0, pow2_pos r⟩ := by
    intro r
    induction r with
    | zero =>
      intro w; simp only [z2Ker]
      have e : q ^ 0 = (1 : F) := by grind
      rw [e]; exact le_refl_f 1
    | succ j ihj =>
      intro w; simp only [z2Ker]
      have hwlt := w.isLt
      have h1 : q ≤ (if w.val % 2 = 0 % 2 then p else q) := by
        split
        · exact le_of_lt_f hqp
        · exact le_refl_f q
      have h2 := ihj ⟨w.val / 2, by have := pow2_succ_eq j; omega⟩
      have h0d : (⟨0 / 2, by have := pow2_succ_eq j; omega⟩ : Fin (2 ^ j)) = ⟨0, pow2_pos j⟩ := rfl
      rw [h0d]
      have h1_nn : (0 : F) ≤ (if w.val % 2 = 0 % 2 then p else q) := by
        split
        · exact le_of_lt_f hp
        · exact le_of_lt_f hq
      have hm := mul_le_mul_f h1 h2 (le_of_lt_f (pow_pos_f hq j)) h1_nn
      have e : q * q ^ j = q ^ (j + 1) := by grind
      rw [e] at hm; exact hm
  intro m z
  let a := z2Ker m p q z ⟨0, pow2_pos m⟩
  let b := z2Ker m p q z (flipIdx m ⟨0, pow2_pos m⟩)
  have ha_pos : (0 : F) < a := z2Ker_pos m hp hq _ _
  have ha_le : a ≤ p ^ m := z2Ker_le_pow_p m hq (le_of_lt_f hqp) _ _
  have ha_ge : q ^ m ≤ a := hlo_q m z
  have hab : a * b = p ^ m * q ^ m := by
    have h1 := hprod m z
    rw [pow_mul_split] at h1; exact h1
  have hnn : (0 : F) ≤ (p ^ m - a) * (a - q ^ m) :=
    mul_nonneg_f (sub_nonneg_of_le_f ha_le) (sub_nonneg_of_le_f ha_ge)
  have hexp : (p ^ m - a) * (a - q ^ m) = ((p ^ m + q ^ m) - (a + b)) * a := by
    have : p ^ m * q ^ m = a * b := hab.symm
    grind
  rw [hexp] at hnn
  apply le_of_sub_nonneg_f
  have hmul : (0 : F) * a ≤ ((p ^ m + q ^ m) - (a + b)) * a := by
    have e : (0 : F) * a = 0 := by grind
    rw [e]; exact hnn
  exact le_of_mul_le_mul_pos_right_f hmul ha_pos

/-- **Theorem 38 (`strong_coupling_ratio_lower_bound`)**: For `L >= 2`, `p > q > 0`, and
    spin-flip-invariant `s > 0` attaining its maximum `w0 = s(0)^2 = s(2^L - 1)^2` on the two
    ground states and bounded by `eps * w0` (`eps >= 0`) on all other `2^L - 2` states:
    `specGap >= w0*(p^L - q^L)`, `lam <= w0*(p^L + q^L + (2^L - 2)*eps*p^L)`, and
    `specRatio >= (p^L - q^L) / (p^L + q^L + (2^L - 2)*eps*p^L)`. -/
theorem strong_coupling_ratio_lower_bound {L : Nat} (hL2 : 2 ≤ L)
    {p q eps : F} (hq : (0 : F) < q) (hqp : q < p) (heps : (0 : F) ≤ eps)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    (hs_even : ∀ x, s (flipIdx L x) = s x)
    (S : OrthogonalSpectralData (2 ^ L) (symKernel (z2Ker L p q) s))
    (h_exc : ∀ y : Fin (2 ^ L), y.val ≠ 0 → y.val ≠ 2 ^ L - 1 →
      s y * s y ≤ eps * (s ⟨0, pow2_pos L⟩ * s ⟨0, pow2_pos L⟩)) :
    let w0 := s ⟨0, pow2_pos L⟩ * s ⟨0, pow2_pos L⟩
    w0 * (p ^ L - q ^ L) ≤ S.specGap ∧
    S.lam ≤ w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) ∧
    (p ^ L - q ^ L) / (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) ≤ S.specRatio := by
  intro w0
  have hp : (0 : F) < p := OrdField.lt_trans hq hqp
  have hw0 : (0 : F) < w0 := OrdField.mul_pos (hs ⟨0, pow2_pos L⟩) (hs ⟨0, pow2_pos L⟩)
  have h2L4 : 4 ≤ 2 ^ L := by
    have h2 : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL2
    omega
  let x0 : Fin (2 ^ L) := ⟨0, pow2_pos L⟩
  let x1 : Fin (2 ^ L) := flipIdx L x0
  have hx1_val : x1.val = 2 ^ L - 1 := by dsimp [x1, flipIdx, x0]
  have h01 : x0 ≠ x1 := by
    intro h; have hv := congrArg Fin.val h
    dsimp [x0, x1, flipIdx] at hv; omega
  have hv_even := perron_even_under_flip L hp hq hs hs_even S.v_pos S.Perron_eq
  let u : Fin (2 ^ L) → F := fun y => if y = x0 then 1 else if y = x1 then -1 else 0
  have hu_perp : inner S.v u = 0 := by
    unfold inner u
    have hc : finSum (2 ^ L) (fun y => S.v y * (if y = x0 then (1 : F) else if y = x1 then -1 else 0)) =
              finSum (2 ^ L) (fun y => (if y = x0 then S.v x0 else 0) + (if y = x1 then -S.v x1 else 0)) := by
      apply finSum_congr; intro y
      by_cases hy0 : y = x0
      · subst hy0; simp only [h01, ↓reduceIte]; grind
      · by_cases hy1 : y = x1
        · subst hy1; simp only [hy0, ↓reduceIte]; grind
        · simp only [hy0, hy1, ↓reduceIte]; grind
    rw [hc, finSum_add, finSum_single, finSum_single]
    have hve := hv_even x0; change S.v x1 = S.v x0 at hve; rw [hve]; grind
  have hu_norm : normSq u = 2 := by
    unfold normSq inner u
    have hc : finSum (2 ^ L) (fun y => (if y = x0 then (1 : F) else if y = x1 then -1 else 0) *
                                       (if y = x0 then (1 : F) else if y = x1 then -1 else 0)) =
              finSum (2 ^ L) (fun y => (if y = x0 then (1 : F) else 0) + (if y = x1 then 1 else 0)) := by
      apply finSum_congr; intro y
      by_cases hy0 : y = x0
      · subst hy0; simp only [h01, ↓reduceIte]; grind
      · by_cases hy1 : y = x1
        · subst hy1; simp only [hy0, ↓reduceIte]; grind
        · simp only [hy0, hy1, ↓reduceIte]; grind
    rw [hc, finSum_add, finSum_single, finSum_single]; grind
  have hu_quad : inner u (matVec (symKernel (z2Ker L p q) s) u) = 2 * w0 * (p ^ L - q ^ L) := by
    have hKu : ∀ x : Fin (2 ^ L),
        matVec (symKernel (z2Ker L p q) s) u x =
        symKernel (z2Ker L p q) s x x0 - symKernel (z2Ker L p q) s x x1 := by
      intro x; unfold matVec u
      have hc : finSum (2 ^ L) (fun y => symKernel (z2Ker L p q) s x y *
                                         (if y = x0 then (1 : F) else if y = x1 then -1 else 0)) =
                finSum (2 ^ L) (fun y => (if y = x0 then symKernel (z2Ker L p q) s x x0 else 0) +
                                         (if y = x1 then -symKernel (z2Ker L p q) s x x1 else 0)) := by
        apply finSum_congr; intro y
        by_cases hy0 : y = x0
        · subst hy0; simp only [h01, ↓reduceIte]; grind
        · by_cases hy1 : y = x1
          · subst hy1; simp only [hy0, ↓reduceIte]; grind
          · simp only [hy0, hy1, ↓reduceIte]; grind
      rw [hc, finSum_add, finSum_single, finSum_single]; grind
    unfold inner
    have hc : finSum (2 ^ L) (fun x => u x * matVec (symKernel (z2Ker L p q) s) u x) =
              finSum (2 ^ L) (fun x => (if x = x0 then matVec (symKernel (z2Ker L p q) s) u x0 else 0) +
                                       (if x = x1 then -matVec (symKernel (z2Ker L p q) s) u x1 else 0)) := by
      apply finSum_congr; intro x; dsimp [u]
      by_cases hx0 : x = x0
      · subst hx0; simp only [h01, ↓reduceIte]; grind
      · by_cases hx1 : x = x1
        · subst hx1; simp only [hx0, ↓reduceIte]; grind
        · simp only [hx0, hx1, ↓reduceIte]; grind
    rw [hc, finSum_add, finSum_single, finSum_single, hKu x0, hKu x1]
    unfold symKernel
    have hs1 : s x1 = s x0 := hs_even x0
    have hd0 : z2Ker L p q x0 x0 = p ^ L := z2Ker_diag L p q x0
    have hd1 : z2Ker L p q x1 x1 = p ^ L := z2Ker_diag L p q x1
    have ha0 : z2Ker L p q x0 x1 = q ^ L := z2Ker_antipodal L p q x0
    have ha1 : z2Ker L p q x1 x0 = q ^ L := by rw [z2Ker_symm]; exact ha0
    rw [hs1, hd0, hd1, ha0, ha1]; dsimp [w0]; grind
  have hsg_lb : w0 * (p ^ L - q ^ L) ≤ S.specGap := by
    have hq_le := S.quadForm_fluct_abs_le 1 hu_perp
    change absF (inner u (matVec (symKernel (z2Ker L p q) s) u)) ≤ S.specGap ^ 1 * normSq u at hq_le
    have h1 := le_trans_f (le_absF _) hq_le
    rw [hu_quad, hu_norm] at h1
    have e1 : S.specGap ^ 1 * 2 = S.specGap * 2 := by grind
    have e2 : 2 * w0 * (p ^ L - q ^ L) = (w0 * (p ^ L - q ^ L)) * 2 := by grind
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_pos_right_f h1 two_pos_f
  have hrow_ub : ∀ x : Fin (2 ^ L),
      finSum (2 ^ L) (fun y => z2Ker L p q x y * (s y * s y)) ≤
      w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) := by
    intro x
    have hsplit : finSum (2 ^ L) (fun y => z2Ker L p q x y * (s y * s y)) =
                  z2Ker L p q x x0 * w0 + z2Ker L p q x x1 * w0 +
                  finSum (2 ^ L) (fun y => if y = x0 ∨ y = x1 then 0 else z2Ker L p q x y * (s y * s y)) := by
      have h1 : finSum (2 ^ L) (fun y => z2Ker L p q x y * (s y * s y)) =
                finSum (2 ^ L) (fun y => ((if y = x0 then z2Ker L p q x x0 * w0 else 0) +
                                          (if y = x1 then z2Ker L p q x x1 * w0 else 0)) +
                                         (if y = x0 ∨ y = x1 then 0 else z2Ker L p q x y * (s y * s y))) := by
        apply finSum_congr; intro y
        by_cases hy0 : y = x0
        · subst hy0; simp only [h01, true_or, ↓reduceIte]; dsimp [w0]; grind
        · by_cases hy1 : y = x1
          · subst hy1
            have hs1 : s x1 = s x0 := hs_even x0
            simp only [hy0, or_true, ↓reduceIte]; rw [hs1]; dsimp [w0]; grind
          · simp only [hy0, hy1, ↓reduceIte]; grind
      rw [h1, finSum_add, finSum_add, finSum_single, finSum_single]
    rw [hsplit]
    have hpair : z2Ker L p q x x0 + z2Ker L p q x x1 ≤ p ^ L + q ^ L :=
      z2Ker_ground_pair_le hq hqp L x
    have hpair_w : z2Ker L p q x x0 * w0 + z2Ker L p q x x1 * w0 ≤ w0 * (p ^ L + q ^ L) := by
      have hm := mul_le_mul_of_nonneg_left_f hpair (le_of_lt_f hw0)
      have e : w0 * (z2Ker L p q x x0 + z2Ker L p q x x1) = z2Ker L p q x x0 * w0 + z2Ker L p q x x1 * w0 := by grind
      rw [e] at hm; exact hm
    have hexc_sum : finSum (2 ^ L) (fun y => if y = x0 ∨ y = x1 then 0 else z2Ker L p q x y * (s y * s y)) ≤
                    w0 * (natF (2 ^ L - 2) * eps * p ^ L) := by
      have hterm_le : ∀ y : Fin (2 ^ L),
          (if y = x0 ∨ y = x1 then (0 : F) else z2Ker L p q x y * (s y * s y)) ≤
          (if y = x0 ∨ y = x1 then 0 else w0 * eps * p ^ L) := by
        intro y
        by_cases hy : y = x0 ∨ y = x1
        · simp only [hy, ↓reduceIte]; exact le_refl_f 0
        · simp only [hy, ↓reduceIte]
          have hy0 : y.val ≠ 0 := fun h => hy (Or.inl (Fin.ext h))
          have hy1 : y.val ≠ 2 ^ L - 1 := fun h => hy (Or.inr (Fin.ext (by omega)))
          have h1 := z2Ker_le_pow_p L hq (le_of_lt_f hqp) x y
          have h2 := h_exc y hy0 hy1
          have hm := mul_le_mul_f h1 h2 (sq_nonneg_f (s y)) (le_of_lt_f (pow_pos_f hp L))
          have e : p ^ L * (eps * w0) = w0 * eps * p ^ L := by grind
          rw [e] at hm; exact hm
      have hconst : finSum (2 ^ L) (fun y => if y = x0 ∨ y = x1 then (0 : F) else w0 * eps * p ^ L) =
                    natF (2 ^ L - 2) * (w0 * eps * p ^ L) := by
        have hsum_all : ∀ (m : Nat) (c : F), finSum m (fun _ => c) = natF m * c := by
          intro m c; induction m with
          | zero => simp [finSum, natF]; grind
          | succ j ihj => simp only [finSum, natF, ihj]; grind
        have htot : finSum (2 ^ L) (fun _ => w0 * eps * p ^ L) =
                    (w0 * eps * p ^ L) + (w0 * eps * p ^ L) +
                    finSum (2 ^ L) (fun y => if y = x0 ∨ y = x1 then 0 else w0 * eps * p ^ L) := by
          have h1 : finSum (2 ^ L) (fun _ => w0 * eps * p ^ L) =
                    finSum (2 ^ L) (fun y => ((if y = x0 then w0 * eps * p ^ L else 0) +
                                              (if y = x1 then w0 * eps * p ^ L else 0)) +
                                             (if y = x0 ∨ y = x1 then 0 else w0 * eps * p ^ L)) := by
            apply finSum_congr; intro y
            by_cases hy0 : y = x0
            · subst hy0; simp only [h01, true_or, ↓reduceIte]; grind
            · by_cases hy1 : y = x1
              · subst hy1; simp only [hy0, or_true, ↓reduceIte]; grind
              · simp only [hy0, hy1, ↓reduceIte]; grind
          rw [h1, finSum_add, finSum_add, finSum_single, finSum_single]
        rw [hsum_all] at htot
        have hnat : natF (2 ^ L) = (natF (2 ^ L - 2) + 2 : F) := by
          have e : 2 ^ L = (2 ^ L - 2) + 2 := by omega
          conv => lhs; rw [e]
          simp only [natF]; grind
        rw [hnat] at htot; grind
      have hle := finSum_le hterm_le
      rw [hconst] at hle
      have e : natF (2 ^ L - 2) * (w0 * eps * p ^ L) = w0 * (natF (2 ^ L - 2) * eps * p ^ L) := by grind
      rw [e] at hle; exact hle
    have hsum := add_le_add_f hpair_w hexc_sum
    have e : w0 * (p ^ L + q ^ L) + w0 * (natF (2 ^ L - 2) * eps * p ^ L) =
             w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) := by grind
    rw [e] at hsum; exact hsum
  have hlam_ub : S.lam ≤ w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) :=
    le_trans_f (frobenius_perron_upper_bound (pow2_pos L) (z2Ker_pos L hp hq) hs S.v_pos S.Perron_eq)
               (finMax_le (pow2_pos L) hrow_ub)
  have hden_pos : (0 : F) < p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L := by
    have h1 := add_pos_f (pow_pos_f hp L) (pow_pos_f hq L)
    have h2 := mul_nonneg_f (mul_nonneg_f (natF_nonneg (F := F) (2 ^ L - 2)) heps) (le_of_lt_f (pow_pos_f hp L))
    have h3 := add_le_add_left_f h2 (p ^ L + q ^ L)
    have e : p ^ L + q ^ L + 0 = p ^ L + q ^ L := by grind
    rw [e] at h3; exact lt_of_lt_of_le_f h1 h3
  have hnum_nn : (0 : F) ≤ p ^ L - q ^ L :=
    sub_nonneg_of_le_f (pow_le_pow_f (le_of_lt_f hq) (le_of_lt_f hqp) L)
  have hrat_lb : (p ^ L - q ^ L) / (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) ≤ S.specRatio := by
    unfold OrthogonalSpectralData.specRatio
    have h1 := div_le_div_of_pos_f hsg_lb S.lam_pos
    have h2 : (w0 * (p ^ L - q ^ L)) / (w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L)) ≤
              (w0 * (p ^ L - q ^ L)) / S.lam := by
      rw [div_le_iff_of_pos_f (OrdField.mul_pos hw0 hden_pos)]
      have hstep := mul_le_mul_of_nonneg_left_f hlam_ub
        (div_nonneg_f (mul_nonneg_f (le_of_lt_f hw0) hnum_nn) S.lam_pos)
      have hlne : S.lam ≠ 0 := ne_of_gt_f S.lam_pos
      have e : w0 * (p ^ L - q ^ L) / S.lam * S.lam = w0 * (p ^ L - q ^ L) := by grind
      rw [e] at hstep; exact hstep
    have heq : (w0 * (p ^ L - q ^ L)) / (w0 * (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L)) =
               (p ^ L - q ^ L) / (p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L) := by
      have hwne : w0 ≠ 0 := ne_of_gt_f hw0
      have hdne : p ^ L + q ^ L + natF (2 ^ L - 2) * eps * p ^ L ≠ 0 := ne_of_gt_f hden_pos
      grind
    rw [← heq]; exact le_trans_f h2 h1
  exact ⟨hsg_lb, hlam_ub, hrat_lb⟩

/-! ### Harmonic-Mean Ostrowski Congruence Upper Bound (Beating Birkhoff at Weak Coupling) -/

/-- **Theorem 39 (`harmonic_ostrowski_upper_bound`)**: For ANY positive-definite symmetric kernel `J`
    with uniform top eigenvector `1` (`<1, J 1> = lam_J * n`), subdominant bound `<y, J y> <= mu2_J ||y||^2`
    on `1^⊥`, and ANY positive dressing `s > 0` (`w = s^2 <= w_max`):
    (1) `specGap(D_s J D_s) <= w_max * mu2_J`,
    (2) `lam(D_s J D_s) >= H(w) * lam_J` where `H(w) = n / Σ_x w(x)^{-1}`,
    (3) `specRatio(D_s J D_s) <= (w_max / H(w)) * (mu2_J / lam_J)`. -/
theorem harmonic_ostrowski_upper_bound {n : Nat}
    {J : Fin n → Fin n → F} {s : Fin n → F}
    (hs : ∀ x, (0 : F) < s x)
    (S : OrthogonalSpectralData n (symKernel J s))
    (hpsd : ∀ j, (0 : F) ≤ S.evals j)
    {lamJ mu2J wmax : F}
    (hlamJ_pos : (0 : F) < lamJ)
    (hmu2J_nn : (0 : F) ≤ mu2J)
    (hJ_top : inner (constOne n) (matVec J (constOne n)) = lamJ * natF n)
    (hJ_sub : ∀ y : Fin n → F, inner (constOne n) y = 0 → inner y (matVec J y) ≤ mu2J * normSq y)
    (hw_ub : ∀ x, s x * s x ≤ wmax) :
    let Hw : F := natF n / finSum n (fun x => (s x * s x)⁻¹)
    S.specGap ≤ wmax * mu2J ∧
    Hw * lamJ ≤ S.lam ∧
    S.specRatio ≤ (wmax / Hw) * (mu2J / lamJ) := by
  intro Hw
  have hn_pos : (0 : F) < natF n := natF_pos S.n_pos
  have hwmax_pos : (0 : F) < wmax :=
    lt_of_lt_of_le_f (OrdField.mul_pos (hs ⟨0, S.n_pos⟩) (hs ⟨0, S.n_pos⟩)) (hw_ub ⟨0, S.n_pos⟩)
  have hsg_ub : S.specGap ≤ wmax * mu2J := by
    apply finMax_le S.n_pos; intro j
    unfold OrthogonalSpectralData.nonTopAbs
    by_cases htop : S.evals j = S.lam
    · simp only [htop, ↓reduceIte]
      exact mul_nonneg_f (le_of_lt_f hwmax_pos) hmu2J_nn
    · simp only [htop, ↓reduceIte]
      rw [absF_of_nonneg (hpsd j)]
      let e := S.evecs j
      let α := inner (dress s e) (constOne n)
      let β := inner (dress s S.v) (constOne n)
      have hβ_pos : (0 : F) < β :=
        finSum_pos_of_nonneg_exists_pos
          (fun x => le_of_lt_f (OrdField.mul_pos (OrdField.mul_pos (hs x) (S.v_pos x)) OrdField.zero_lt_one))
          ⟨0, S.n_pos⟩
          (OrdField.mul_pos (OrdField.mul_pos (hs ⟨0, S.n_pos⟩) (S.v_pos ⟨0, S.n_pos⟩)) OrdField.zero_lt_one)
      let x : Fin n → F := fun i => α * S.v i - β * e i
      have hv_perp_e : inner S.v e = 0 :=
        non_top_eigenmode_perp_perron S.K_symm S.Perron_eq (S.evecs_eigen j) htop
      have hx_norm : normSq x = (α * α) * normSq S.v + (β * β) * normSq e := by
        unfold normSq x
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_comm e S.v, hv_perp_e]
        grind
      have hx_pos : (0 : F) < normSq x := by
        rw [hx_norm]
        have h1 : (0 : F) ≤ (α * α) * normSq S.v := mul_nonneg_f (sq_nonneg_f α) (normSq_nonneg S.v)
        have h2 : (0 : F) < (β * β) * normSq e :=
          OrdField.mul_pos (OrdField.mul_pos hβ_pos hβ_pos) (S.evecs_normSq_pos j)
        have h3 := add_le_add_right_f h1 ((β * β) * normSq e)
        have e0 : (0 : F) + (β * β) * normSq e = (β * β) * normSq e := by grind
        rw [e0] at h3; exact lt_of_lt_of_le_f h2 h3
      have hmu_le_lam : S.evals j ≤ S.lam :=
        le_trans_f (le_absF _) (perron_abs_eigval_le S.K_pos S.v_pos S.Perron_eq (S.evec_exists_ne_zero j) (S.evecs_eigen j))
      have hx_quad : inner x (matVec (symKernel J s) x) =
                     (α * α) * S.lam * normSq S.v + (β * β) * S.evals j * normSq e := by
        have hKx : matVec (symKernel J s) x = fun i => α * (S.lam * S.v i) - β * (S.evals j * e i) := by
          have hx' : x = fun i => α * S.v i + (-β) * e i := by funext i; dsimp [x]; grind
          rw [hx', matVec_add, matVec_smul, matVec_smul, S.Perron_eq, S.evecs_eigen j]
          funext i; grind
        rw [hKx]; dsimp [x]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_right,
            inner_comm e S.v, hv_perp_e]
        change α * (α * (S.lam * normSq S.v)) - α * (β * (S.evals j * 0)) -
               (β * (α * (S.lam * 0)) - β * (β * (S.evals j * normSq e))) = _
        grind
      have hlo : S.evals j * normSq x ≤ inner x (matVec (symKernel J s) x) := by
        rw [hx_norm, hx_quad]
        have h1 : (α * α) * S.evals j * normSq S.v ≤ (α * α) * S.lam * normSq S.v := by
          have hm := mul_le_mul_of_nonneg_left_f hmu_le_lam (sq_nonneg_f α)
          exact mul_le_mul_of_nonneg_right_f hm (normSq_nonneg S.v)
        have h2 := add_le_add_right_f h1 ((β * β) * S.evals j * normSq e)
        have e1 : S.evals j * ((α * α) * normSq S.v + (β * β) * normSq e) =
                  (α * α) * S.evals j * normSq S.v + (β * β) * S.evals j * normSq e := by grind
        rw [e1]; exact h2
      let y := dress s x
      have hy_perp : inner (constOne n) y = 0 := by
        rw [inner_comm]
        have hd : y = fun i => α * dress s S.v i - β * dress s e i := by
          funext i; unfold y dress x; grind
        rw [hd, inner_sub_left, inner_smul_left, inner_smul_left]
        dsimp [α, β]; grind
      have hcong : inner x (matVec (symKernel J s) x) = inner y (matVec J y) := by
        unfold inner matVec symKernel y dress
        apply finSum_congr; intro i
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr; intro k; grind
      have hy_norm : normSq y ≤ wmax * normSq x := by
        unfold normSq inner y dress
        rw [← finSum_mul_left]
        apply finSum_le; intro i
        have hm := mul_le_mul_of_nonneg_right_f (hw_ub i) (sq_nonneg_f (x i))
        have e1 : (s i * x i) * (s i * x i) = (s i * s i) * (x i * x i) := by grind
        rw [e1]; exact hm
      have hhi : inner x (matVec (symKernel J s) x) ≤ (wmax * mu2J) * normSq x := by
        rw [hcong]
        have h1 := hJ_sub y hy_perp
        have h2 := mul_le_mul_of_nonneg_left_f hy_norm hmu2J_nn
        have e : mu2J * (wmax * normSq x) = (wmax * mu2J) * normSq x := by grind
        rw [e] at h2; exact le_trans_f h1 h2
      exact le_of_mul_le_mul_pos_right_f (le_trans_f hlo hhi) hx_pos
  have hsum_inv_pos : (0 : F) < finSum n (fun x => (s x * s x)⁻¹) :=
    finSum_pos_of_nonneg_exists_pos
      (fun x => le_of_lt_f (inv_pos_f (OrdField.mul_pos (hs x) (hs x))))
      ⟨0, S.n_pos⟩
      (inv_pos_f (OrdField.mul_pos (hs ⟨0, S.n_pos⟩) (hs ⟨0, S.n_pos⟩)))
  have hHw_pos : (0 : F) < Hw := div_pos_f hn_pos hsum_inv_pos
  have hlam_lb : Hw * lamJ ≤ S.lam := by
    let z : Fin n → F := fun i => (s i)⁻¹
    have hz_norm : normSq z = finSum n (fun x => (s x * s x)⁻¹) := by
      unfold normSq inner z
      apply finSum_congr; intro x
      have hne : s x ≠ 0 := ne_of_gt_f (hs x)
      grind
    have hz_quad : inner z (matVec (symKernel J s) z) = lamJ * natF n := by
      have h1 : inner z (matVec (symKernel J s) z) = inner (constOne n) (matVec J (constOne n)) := by
        unfold inner matVec symKernel z constOne
        apply finSum_congr; intro x
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr; intro y
        have hnx : s x ≠ 0 := ne_of_gt_f (hs x)
        have hny : s y ≠ 0 := ne_of_gt_f (hs y)
        grind
      rw [h1, hJ_top]
    have hray_ub : inner z (matVec (symKernel J s) z) ≤ S.lam * normSq z := by
      have h1 := S.spectral_bilin 1 z z
      change inner z (matVec (symKernel J s) z) =
             finSum n (fun j => S.evals j ^ 1 * (inner (S.evecs j) z * inner (S.evecs j) z) / normSq (S.evecs j)) at h1
      rw [h1, S.parseval_normSq z, ← finSum_mul_left]
      apply finSum_le; intro j
      have hmu_le : S.evals j ≤ S.lam :=
        le_trans_f (le_absF _) (perron_abs_eigval_le S.K_pos S.v_pos S.Perron_eq (S.evec_exists_ne_zero j) (S.evecs_eigen j))
      have hc_nn : (0 : F) ≤ (inner (S.evecs j) z * inner (S.evecs j) z) / normSq (S.evecs j) :=
        div_nonneg_f (sq_nonneg_f _) (S.evecs_normSq_pos j)
      have hm := mul_le_mul_of_nonneg_right_f hmu_le hc_nn
      have e : S.evals j ^ 1 * (inner (S.evecs j) z * inner (S.evecs j) z) / normSq (S.evecs j) =
               S.evals j * ((inner (S.evecs j) z * inner (S.evecs j) z) / normSq (S.evecs j)) := by grind
      rw [e]; exact hm
    rw [hz_quad, hz_norm] at hray_ub
    have hdiv := div_le_div_of_pos_f hray_ub hsum_inv_pos
    have hne : finSum n (fun x => (s x * s x)⁻¹) ≠ 0 := ne_of_gt_f hsum_inv_pos
    have e1 : lamJ * natF n / finSum n (fun x => (s x * s x)⁻¹) = Hw * lamJ := by dsimp [Hw]; grind
    have e2 : S.lam * finSum n (fun x => (s x * s x)⁻¹) / finSum n (fun x => (s x * s x)⁻¹) = S.lam := by grind
    rw [e1, e2] at hdiv; exact hdiv
  have hrat_ub : S.specRatio ≤ (wmax / Hw) * (mu2J / lamJ) := by
    unfold OrthogonalSpectralData.specRatio
    have h1 := div_le_div_of_pos_f hsg_ub S.lam_pos
    have h2 : (wmax * mu2J) / S.lam ≤ (wmax * mu2J) / (Hw * lamJ) := by
      rw [div_le_iff_of_pos_f S.lam_pos]
      have hnum_nn := mul_nonneg_f (le_of_lt_f hwmax_pos) hmu2J_nn
      have hstep := mul_le_mul_of_nonneg_left_f hlam_lb (div_nonneg_f hnum_nn (OrdField.mul_pos hHw_pos hlamJ_pos))
      have hne : Hw * lamJ ≠ 0 := ne_of_gt_f (OrdField.mul_pos hHw_pos hlamJ_pos)
      have e : wmax * mu2J / (Hw * lamJ) * (Hw * lamJ) = wmax * mu2J := by grind
      rw [e] at hstep; exact hstep
    have heq : (wmax * mu2J) / (Hw * lamJ) = (wmax / Hw) * (mu2J / lamJ) := by
      have h1ne : Hw ≠ 0 := ne_of_gt_f hHw_pos
      have h2ne : lamJ ≠ 0 := ne_of_gt_f hlamJ_pos
      grind
    rw [← heq]; exact le_trans_f h1 h2
  exact ⟨hsg_ub, hlam_lb, hrat_ub⟩

/-- **Theorem 40 (`coupled_harmonic_ostrowski_bound`)**: Specialization to the coupled Z_2^L slice
    for EVERY `L >= 1`, `p > q > 0`, and positive dressing `s > 0` (`w = s^2 <= w_max`):
    `specRatio(K_{L,p,q,s}) <= (w_max / H(w)) * ((p - q) / (p + q))`. -/
theorem coupled_harmonic_ostrowski_bound {L : Nat} (hL : 1 ≤ L)
    {p q wmax : F} (hq : (0 : F) < q) (hqp : q < p)
    {s : Fin (2 ^ L) → F} (hs : ∀ x, (0 : F) < s x)
    (hw_ub : ∀ x, s x * s x ≤ wmax)
    (S : OrthogonalSpectralData (2 ^ L) (symKernel (z2Ker L p q) s)) :
    let Hw : F := natF (2 ^ L) / finSum (2 ^ L) (fun x => (s x * s x)⁻¹)
    S.specRatio ≤ (wmax / Hw) * ((p - q) / (p + q)) := by
  intro Hw
  have hppq : (0 : F) < p + q := add_pos_f (OrdField.lt_trans hq hqp) hq
  have hpmq : (0 : F) < p - q := sub_pos_of_lt_f hqp
  have htop_eig : matVec (z2Ker L p q) (constOne (2 ^ L)) = fun x => (p + q) ^ L * constOne (2 ^ L) x := by
    have h := walsh_eigen_z2Ker L p q ⟨0, pow2_pos L⟩
    rw [walsh_zero] at h
    have hev : walshEval L p q ⟨0, pow2_pos L⟩ = (p + q) ^ L := by
      unfold walshEval
      have hpc : popcount L ⟨0, pow2_pos L⟩ = 0 := (popcount_eq_zero_iff L ⟨0, pow2_pos L⟩).mpr rfl
      rw [hpc]
      have e1 : L - 0 = L := by omega
      rw [e1]; grind
    rw [hev] at h; exact h
  have hJ_top : inner (constOne (2 ^ L)) (matVec (z2Ker L p q) (constOne (2 ^ L))) =
                (p + q) ^ L * natF (2 ^ L) := by
    rw [htop_eig, inner_smul_right]
    have h1 : inner (constOne (F := F) (2 ^ L)) (constOne (F := F) (2 ^ L)) = natF (F := F) (2 ^ L) := by
      unfold inner constOne
      have hsum : ∀ m : Nat, finSum m (fun _ : Fin m => (1 : F) * (1 : F)) = natF (F := F) m := by
        intro m; induction m with
        | zero => rfl
        | succ j ihj =>
          change finSum j (fun _ : Fin j => (1 : F) * (1 : F)) + (1 : F) * (1 : F) = natF (F := F) j + 1
          rw [ihj]; grind
      exact hsum (2 ^ L)
    rw [h1]
  have hres := harmonic_ostrowski_upper_bound hs S
    (fun j => le_of_lt_f (coupled_K_evals_pos L hq hqp hs S j))
    (lamJ := (p + q) ^ L)
    (mu2J := (p + q) ^ (L - 1) * (p - q))
    (pow_pos_f hppq L)
    (le_of_lt_f (OrdField.mul_pos (pow_pos_f hppq (L - 1)) hpmq))
    hJ_top
    (fun y hy => decoupled_fluct_bound_uniform hL hq hqp hy)
    hw_ub
  have hrat_eq : ((p + q) ^ (L - 1) * (p - q)) / ((p + q) ^ L) = (p - q) / (p + q) := by
    have eL : L = (L - 1) + 1 := by omega
    have ep : (p + q) ^ L = (p + q) ^ (L - 1) * (p + q) := by
      conv => lhs; rw [eL]
      grind
    rw [ep]
    have hne1 : (p + q) ^ (L - 1) ≠ 0 := ne_of_gt_f (pow_pos_f hppq (L - 1))
    have hne2 : p + q ≠ 0 := ne_of_gt_f hppq
    grind
  have h3 := hres.2.2
  rw [hrat_eq] at h3; exact h3

end CoupledZ2

/-! ### Complete All-Rational L = 2 Coupled Z_2^2 Witness Over `QField` -/

section L2RationalWitness

/-- Coupled Z_2^2 dressing `s_wit = (4, 1, 1, 4)` (`w+ = 16, w- = 1`) and temporal parameters `p = 7, q = 4`. -/
def s_L2_wit (x : Fin 4) : QField :=
  if x.val = 0 ∨ x.val = 3 then 4 else 1

def K_L2_wit : Fin 4 → Fin 4 → QField :=
  symKernel (z2Ker 2 (7 : QField) 4) s_L2_wit

/-- Exact orthogonal eigenbasis of `K_L2_wit` with exact integer eigenvalues `(1089, 528, 33, 16)`. -/
def e0_L2 (x : Fin 4) : QField := if x.val = 0 ∨ x.val = 3 then 32 else 7
def e1_L2 (x : Fin 4) : QField := if x.val = 0 then 1 else if x.val = 3 then -1 else 0
def e2_L2 (x : Fin 4) : QField := if x.val = 1 then 1 else if x.val = 2 then -1 else 0
def e3_L2 (x : Fin 4) : QField := if x.val = 0 ∨ x.val = 3 then 7 else -32

def evals_L2_wit (j : Fin 4) : QField :=
  match j.val with
  | 0 => 1089
  | 1 => 528
  | 2 => 33
  | _ => 16

def evecs_L2_wit (j : Fin 4) : Fin 4 → QField :=
  match j.val with
  | 0 => e0_L2
  | 1 => e1_L2
  | 2 => e2_L2
  | _ => e3_L2

private theorem qf_pos_lit {k : Nat} (hk : 0 < k) : (0 : QField) < (k : QField) := by
  change (0 : Int) * 1 < (k : Int) * 1; omega

private theorem finSum4_eq {F : Type} [OrdField F] (f : Fin 4 → F) :
    finSum 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [finSum]; grind

private theorem K_L2_wit_eval :
    ∀ x y : Fin 4,
      K_L2_wit x y =
        (if x.val = 0 ∨ x.val = 3 then (4 : QField) else 1) *
        ((if x.val % 2 = y.val % 2 then (7 : QField) else 4) *
         (if (x.val / 2) % 2 = (y.val / 2) % 2 then (7 : QField) else 4)) *
        (if y.val = 0 ∨ y.val = 3 then (4 : QField) else 1) := by
  intro x y; unfold K_L2_wit symKernel s_L2_wit z2Ker
  simp only [z2Ker]; grind

private theorem K_L2_eig0 : matVec K_L2_wit e0_L2 = fun x => (1089 : QField) * e0_L2 x := by
  funext x; unfold matVec; rw [finSum4_eq]
  rw [K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval]
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [e0_L2]; grind

private theorem K_L2_eig1 : matVec K_L2_wit e1_L2 = fun x => (528 : QField) * e1_L2 x := by
  funext x; unfold matVec; rw [finSum4_eq]
  rw [K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval]
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [e1_L2]; grind

private theorem K_L2_eig2 : matVec K_L2_wit e2_L2 = fun x => (33 : QField) * e2_L2 x := by
  funext x; unfold matVec; rw [finSum4_eq]
  rw [K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval]
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [e2_L2]; grind

private theorem K_L2_eig3 : matVec K_L2_wit e3_L2 = fun x => (16 : QField) * e3_L2 x := by
  funext x; unfold matVec; rw [finSum4_eq]
  rw [K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval, K_L2_wit_eval]
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [e3_L2]; grind

private theorem normSq_e0_L2 : normSq e0_L2 = 2146 := by
  unfold normSq inner; rw [finSum4_eq]; simp [e0_L2]; grind

private theorem normSq_e1_L2 : normSq e1_L2 = 2 := by
  unfold normSq inner; rw [finSum4_eq]; simp [e1_L2]; grind

private theorem normSq_e2_L2 : normSq e2_L2 = 2 := by
  unfold normSq inner; rw [finSum4_eq]; simp [e2_L2]; grind

private theorem normSq_e3_L2 : normSq e3_L2 = 2146 := by
  unfold normSq inner; rw [finSum4_eq]; simp [e3_L2]; grind

private theorem inner_e0_L2 (u : Fin 4 → QField) :
    inner e0_L2 u = 32 * u ⟨0, by omega⟩ + 7 * u ⟨1, by omega⟩ + 7 * u ⟨2, by omega⟩ + 32 * u ⟨3, by omega⟩ := by
  unfold inner; rw [finSum4_eq]; simp [e0_L2]

private theorem inner_e1_L2 (u : Fin 4 → QField) :
    inner e1_L2 u = u ⟨0, by omega⟩ - u ⟨3, by omega⟩ := by
  unfold inner; rw [finSum4_eq]; simp [e1_L2]; grind

private theorem inner_e2_L2 (u : Fin 4 → QField) :
    inner e2_L2 u = u ⟨1, by omega⟩ - u ⟨2, by omega⟩ := by
  unfold inner; rw [finSum4_eq]; simp [e2_L2]; grind

private theorem inner_e3_L2 (u : Fin 4 → QField) :
    inner e3_L2 u = 7 * u ⟨0, by omega⟩ - 32 * u ⟨1, by omega⟩ - 32 * u ⟨2, by omega⟩ + 7 * u ⟨3, by omega⟩ := by
  unfold inner; rw [finSum4_eq]; simp [e3_L2]; grind

/-- **Theorem 41 (`L2_rational_witness_spectral`)**: Full machine-checked `OrthogonalSpectralData`
    over `QField` for the coupled Z_2^2 witness `(p = 7, q = 4, s+ = 4, s- = 1)`. -/
def L2_rational_witness_spectral : OrthogonalSpectralData 4 K_L2_wit where
  n_pos := by omega
  K_pos := fun x y => by
    unfold K_L2_wit symKernel
    have hs : ∀ z : Fin 4, (0 : QField) < s_L2_wit z := fun z => by
      unfold s_L2_wit; split; exact qf_pos_lit (k := 4) (by omega); exact OrdField.zero_lt_one
    exact OrdField.mul_pos (OrdField.mul_pos (hs x) (z2Ker_pos 2 (qf_pos_lit (k := 7) (by omega)) (qf_pos_lit (k := 4) (by omega)) x y)) (hs y)
  K_symm := fun x y => by
    unfold K_L2_wit symKernel; rw [z2Ker_symm]; grind
  v := e0_L2
  lam := 1089
  v_pos := fun x => by
    unfold e0_L2; split
    · exact qf_pos_lit (k := 32) (by omega)
    · exact qf_pos_lit (k := 7) (by omega)
  Perron_eq := K_L2_eig0
  evals := evals_L2_wit
  evecs := evecs_L2_wit
  evecs_normSq_pos := fun j => by
    match j with
    | ⟨0, _⟩ => change (0 : QField) < normSq e0_L2; rw [normSq_e0_L2]; exact qf_pos_lit (k := 2146) (by omega)
    | ⟨1, _⟩ => change (0 : QField) < normSq e1_L2; rw [normSq_e1_L2]; exact qf_pos_lit (k := 2) (by omega)
    | ⟨2, _⟩ => change (0 : QField) < normSq e2_L2; rw [normSq_e2_L2]; exact qf_pos_lit (k := 2) (by omega)
    | ⟨3, _⟩ => change (0 : QField) < normSq e3_L2; rw [normSq_e3_L2]; exact qf_pos_lit (k := 2146) (by omega)
  evecs_eigen := fun j => by
    match j with
    | ⟨0, _⟩ => exact K_L2_eig0
    | ⟨1, _⟩ => exact K_L2_eig1
    | ⟨2, _⟩ => exact K_L2_eig2
    | ⟨3, _⟩ => exact K_L2_eig3
  parseval_normSq := fun u => by
    have h2 : (2 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 2) (by omega))
    have h2146 : (2146 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 2146) (by omega))
    rw [finSum4_eq]
    change normSq u =
      (inner e0_L2 u * inner e0_L2 u) / normSq e0_L2 +
      (inner e1_L2 u * inner e1_L2 u) / normSq e1_L2 +
      (inner e2_L2 u * inner e2_L2 u) / normSq e2_L2 +
      (inner e3_L2 u * inner e3_L2 u) / normSq e3_L2
    rw [normSq_e0_L2, normSq_e1_L2, normSq_e2_L2, normSq_e3_L2,
        inner_e0_L2, inner_e1_L2, inner_e2_L2, inner_e3_L2]
    unfold normSq inner; rw [finSum4_eq]
    generalize u ⟨0, by omega⟩ = u0
    generalize u ⟨1, by omega⟩ = u1
    generalize u ⟨2, by omega⟩ = u2
    generalize u ⟨3, by omega⟩ = u3
    grind
  spectral_bilin := fun N u w => by
    have h2 : (2 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 2) (by omega))
    have h2146 : (2146 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 2146) (by omega))
    let c0 := inner e0_L2 w / 2146
    let c1 := inner e1_L2 w / 2
    let c2 := inner e2_L2 w / 2
    let c3 := inner e3_L2 w / 2146
    have hweq : w = fun x => (c0 * e0_L2 x + c1 * e1_L2 x) + (c2 * e2_L2 x + c3 * e3_L2 x) := by
      funext x
      dsimp [c0, c1, c2, c3]
      rw [inner_e0_L2, inner_e1_L2, inner_e2_L2, inner_e3_L2]
      match x with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [e0_L2, e1_L2, e2_L2, e3_L2]; grind
    have hpow : matPowAct K_L2_wit N w =
                fun x => (c0 * ((1089 : QField) ^ N * e0_L2 x) + c1 * ((528 : QField) ^ N * e1_L2 x)) +
                         (c2 * ((33 : QField) ^ N * e2_L2 x) + c3 * ((16 : QField) ^ N * e3_L2 x)) := by
      conv => lhs; rw [hweq]
      rw [matPowAct_add, matPowAct_add, matPowAct_add,
          matPowAct_smul, matPowAct_smul, matPowAct_smul, matPowAct_smul,
          matPowAct_eigen K_L2_eig0 N, matPowAct_eigen K_L2_eig1 N,
          matPowAct_eigen K_L2_eig2 N, matPowAct_eigen K_L2_eig3 N]
    rw [hpow]
    rw [inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    rw [inner_comm u e0_L2, inner_comm u e1_L2, inner_comm u e2_L2, inner_comm u e3_L2]
    rw [finSum4_eq]
    change c0 * ((1089 : QField) ^ N * inner e0_L2 u) + c1 * ((528 : QField) ^ N * inner e1_L2 u) +
           (c2 * ((33 : QField) ^ N * inner e2_L2 u) + c3 * ((16 : QField) ^ N * inner e3_L2 u)) =
           (1089 : QField) ^ N * (inner e0_L2 u * inner e0_L2 w) / normSq e0_L2 +
           (528 : QField) ^ N * (inner e1_L2 u * inner e1_L2 w) / normSq e1_L2 +
           (33 : QField) ^ N * (inner e2_L2 u * inner e2_L2 w) / normSq e2_L2 +
           (16 : QField) ^ N * (inner e3_L2 u * inner e3_L2 w) / normSq e3_L2
    rw [normSq_e0_L2, normSq_e1_L2, normSq_e2_L2, normSq_e3_L2]
    dsimp [c0, c1, c2, c3]
    grind

/-- **Theorem 42 (`L2_rational_witness_values`)**: Exact verification of `specGap = 528`,
    `specRatio = 16/33`, `perronOverlapSq = 36450/1073`, and `Z_0 = 34` for the L = 2 rational witness. -/
theorem L2_rational_witness_values :
    L2_rational_witness_spectral.specGap = 528 ∧
    L2_rational_witness_spectral.specRatio = (16 : QField) / 33 ∧
    L2_rational_witness_spectral.perronOverlapSq s_L2_wit = (36450 : QField) / 1073 ∧
    normSq s_L2_wit = 34 := by
  have h1089 : (1089 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 1089) (by omega))
  have h33 : (33 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 33) (by omega))
  have h1073 : (1073 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 1073) (by omega))
  have h2146 : (2146 : QField) ≠ 0 := ne_of_gt_f (qf_pos_lit (k := 2146) (by omega))
  have hneq : ∀ a b : Nat, a < b → (a : QField) ≠ (b : QField) := fun a b hab h => by
    have hlt : (a : QField) < (b : QField) := by
      change (a : Int) * 1 < (b : Int) * 1; omega
    exact ne_of_lt_f hlt h
  have h0 : L2_rational_witness_spectral.nonTopAbs ⟨0, by omega⟩ = 0 := by
    unfold OrthogonalSpectralData.nonTopAbs
    have heq : L2_rational_witness_spectral.evals ⟨0, by omega⟩ = L2_rational_witness_spectral.lam := rfl
    simp only [heq, ↓reduceIte]
  have h1 : L2_rational_witness_spectral.nonTopAbs ⟨1, by omega⟩ = 528 := by
    unfold OrthogonalSpectralData.nonTopAbs
    have hne : L2_rational_witness_spectral.evals ⟨1, by omega⟩ ≠ L2_rational_witness_spectral.lam :=
      hneq 528 1089 (by omega)
    simp only [hne, ↓reduceIte]
    exact absF_of_nonneg (le_of_lt_f (qf_pos_lit (k := 528) (by omega)))
  have h2 : L2_rational_witness_spectral.nonTopAbs ⟨2, by omega⟩ = 33 := by
    unfold OrthogonalSpectralData.nonTopAbs
    have hne : L2_rational_witness_spectral.evals ⟨2, by omega⟩ ≠ L2_rational_witness_spectral.lam :=
      hneq 33 1089 (by omega)
    simp only [hne, ↓reduceIte]
    exact absF_of_nonneg (le_of_lt_f (qf_pos_lit (k := 33) (by omega)))
  have h3 : L2_rational_witness_spectral.nonTopAbs ⟨3, by omega⟩ = 16 := by
    unfold OrthogonalSpectralData.nonTopAbs
    have hne : L2_rational_witness_spectral.evals ⟨3, by omega⟩ ≠ L2_rational_witness_spectral.lam :=
      hneq 16 1089 (by omega)
    simp only [hne, ↓reduceIte]
    exact absF_of_nonneg (le_of_lt_f (qf_pos_lit (k := 16) (by omega)))
  have hsg : L2_rational_witness_spectral.specGap = 528 := by
    change maxF (maxF (maxF (L2_rational_witness_spectral.nonTopAbs ⟨0, by omega⟩)
                            (L2_rational_witness_spectral.nonTopAbs ⟨1, by omega⟩))
                      (L2_rational_witness_spectral.nonTopAbs ⟨2, by omega⟩))
                (L2_rational_witness_spectral.nonTopAbs ⟨3, by omega⟩) = 528
    rw [h0, h1, h2, h3]
    have c1 : (0 : QField) ≤ 528 := le_of_lt_f (qf_pos_lit (k := 528) (by omega))
    have c2 : ¬ ((528 : QField) ≤ 33) := fun h =>
      OrdField.lt_irrefl (33 : QField)
        (lt_of_lt_of_le_f (show (33 : QField) < 528 by change (33 : Int) * 1 < 528 * 1; omega) h)
    have c3 : ¬ ((528 : QField) ≤ 16) := fun h =>
      OrdField.lt_irrefl (16 : QField)
        (lt_of_lt_of_le_f (show (16 : QField) < 528 by change (16 : Int) * 1 < 528 * 1; omega) h)
    unfold maxF
    simp only [c1, c2, c3, ↓reduceIte]
  have hrat : L2_rational_witness_spectral.specRatio = (16 : QField) / 33 := by
    unfold OrthogonalSpectralData.specRatio; rw [hsg]
    change (528 : QField) / 1089 = 16 / 33; grind
  have hcsq : L2_rational_witness_spectral.perronOverlapSq s_L2_wit = (36450 : QField) / 1073 := by
    unfold OrthogonalSpectralData.perronOverlapSq
    change (inner e0_L2 s_L2_wit * inner e0_L2 s_L2_wit) / normSq e0_L2 = 36450 / 1073
    rw [normSq_e0_L2, inner_e0_L2]
    simp [s_L2_wit]; grind
  have hZ0 : normSq s_L2_wit = 34 := by
    unfold normSq inner; rw [finSum4_eq]; simp [s_L2_wit]; grind
  exact ⟨hsg, hrat, hcsq, hZ0⟩

end L2RationalWitness

end FluctuationModulus
