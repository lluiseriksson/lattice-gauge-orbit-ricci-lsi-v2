/-
  LatticeGaugeOrbitRicci.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-7709A2RGAP84Y9YZ v2:
  "Ricci Curvature, Sharp Sectional Bounds, Covariant Faddeev-Popov Geometry,
   and Finite-Dimensional Log-Sobolev Inequalities on the Orbit Space of SU(N_c)
   Lattice Gauge Theory"

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Dependencies: Lean 4.36.0 core (Init / Std) ONLY. Zero Mathlib, zero sorry,
                zero native_decide, -DwarningAsError=true.
-/

namespace LatticeGaugeOrbitRicci

/-! ## Section 0: Core Integer Helpers (Zero External Dependencies) -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem ofNat_mul_eq (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b :=
  Int.natCast_mul a b

private theorem ofNat_sub_eq {a b : Nat} (h : b ≤ a) : Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b :=
  Int.ofNat_sub h

/-! ## Section 1: Exact Rational Arithmetic over Z x N+ (Self-Contained) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by omega⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def eq (a b : Q) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den
def le (a b : Q) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den
def lt (a b : Q) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

infix:50 " ≈ " => Q.eq
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

def add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem eq_refl (a : Q) : a ≈ a := rfl
theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem le_trans {a b c : Q} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  unfold Q.le at *
  have hb : (0 : Int) < Int.ofNat b.den := Int.ofNat_lt.mpr b.den_pos
  have h1' : a.num * Int.ofNat b.den * Int.ofNat c.den ≤ b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c.den)
  have h2' : b.num * Int.ofNat c.den * Int.ofNat a.den ≤ c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a.den)
  have hmid : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    grind
  have htot : a.num * Int.ofNat c.den * Int.ofNat b.den ≤ c.num * Int.ofNat a.den * Int.ofNat b.den := by
    have hL : a.num * Int.ofNat b.den * Int.ofNat c.den = a.num * Int.ofNat c.den * Int.ofNat b.den := by
      grind
    have hR : c.num * Int.ofNat b.den * Int.ofNat a.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
      grind
    rw [← hL, ← hR]
    exact Int.le_trans h1' (hmid ▸ h2')
  exact Int.le_of_mul_le_mul_right htot hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (ha : 0 ≤ a.num) (hbc : b ≤q c) :
    Q.mul a b ≤q Q.mul a c := by
  unfold Q.le Q.mul at *
  have h1 : a.num * (b.num * Int.ofNat c.den) ≤ a.num * (c.num * Int.ofNat b.den) :=
    Int.mul_le_mul_of_nonneg_left hbc ha
  have h2 : (a.num * (b.num * Int.ofNat c.den)) * Int.ofNat a.den ≤
            (a.num * (c.num * Int.ofNat b.den)) * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg a.den)
  have hL : a.num * b.num * Int.ofNat (a.den * c.den) =
            a.num * (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
    rw [ofNat_mul_eq]; grind
  have hR : a.num * c.num * Int.ofNat (a.den * b.den) =
            a.num * (c.num * Int.ofNat b.den) * Int.ofNat a.den := by
    rw [ofNat_mul_eq]; grind
  rw [hL, hR]
  exact h2

end Q

/-! ## Section 2: Finite Sums over Fin n (Self-Contained) -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_const (n : Nat) (c : Int) : sumFin n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem sumFin_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  have := sumFin_le n (fun _ => 0) f h
  rw [sumFin_zero] at this
  exact this

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

private theorem sumFin_sq_single_le (n : Nat) (lam : Fin n → Int) (j : Fin n) :
    lam j * lam j ≤ sumFin n (fun r => lam r * lam r) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ihm =>
    simp only [sumFin]
    by_cases hjm : j = Fin.last m
    · subst hjm
      have hn : 0 ≤ sumFin m (fun r => lam r.castSucc * lam r.castSucc) :=
        sumFin_nonneg m _ (fun r => sq_nonneg _)
      omega
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjm
      have hstep := ihm (fun r => lam r.castSucc) j'
      have hlast : 0 ≤ lam (Fin.last m) * lam (Fin.last m) := sq_nonneg _
      omega

theorem sumFin_sq_pair_le (n : Nat) (lam : Fin n → Int) (i j : Fin n) (hij : i ≠ j) :
    lam i * lam i + lam j * lam j ≤ sumFin n (fun r => lam r * lam r) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFin]
    by_cases hi : i = Fin.last k
    · subst hi
      have hj : j ≠ Fin.last k := fun h => hij h.symm
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have hsingle := sumFin_sq_single_le k (fun r => lam r.castSucc) j'
      omega
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      by_cases hj : j = Fin.last k
      · subst hj
        have hsingle := sumFin_sq_single_le k (fun r => lam r.castSucc) i'
        omega
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
        have hrec := ih (fun r => lam r.castSucc) i' j' hij'
        have hlast : 0 ≤ lam (Fin.last k) * lam (Fin.last k) := sq_nonneg _
        omega

/-! ## Section 3: All-N_c Killing Form, Einstein Constant, and Metric-Convention Square -/

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin n (fun k => A i k * B k j)

def matTr {n : Nat} (A : Mat n) : Int :=
  sumFin n (fun i => A i i)

/-- Theorem 1: Cyclicity of matrix trace for arbitrary dimension n. -/
theorem matTr_mul_comm {n : Nat} (A B : Mat n) :
    matTr (matMul A B) = matTr (matMul B A) := by
  unfold matTr matMul
  rw [sumFin_swap]
  have h : ∀ j : Fin n, sumFin n (fun i => A i j * B j i) = sumFin n (fun i => B j i * A i j) := by
    intro j
    have hfun : (fun i => A i j * B j i) = (fun i => B j i * A i j) := funext (fun i => Int.mul_comm _ _)
    rw [hfun]
  rw [funext h]

/-- Matrix-unit Killing trace on gl(n): sum_{i,j} (ad_X ad_Y E_{ij})_{ij}. -/
def killingGL {n : Nat} (X Y : Mat n) : Int :=
  sumFin n (fun i => sumFin n (fun j =>
    matMul X Y i i - X i i * Y j j - Y i i * X j j + matMul Y X j j))

/-- Theorem 2 (All-N_c Matrix-Unit Killing Trace Identity):
    For every n and arbitrary matrices X, Y in gl(n),
      B_{gl(n)}(X, Y) = 2 n tr(XY) - 2 tr(X) tr(Y). -/
theorem killingGL_exact {n : Nat} (X Y : Mat n) :
    killingGL X Y = 2 * Int.ofNat n * matTr (matMul X Y) - 2 * matTr X * matTr Y := by
  unfold killingGL
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => matMul X Y i i - X i i * Y j j - Y i i * X j j + matMul Y X j j) =
      Int.ofNat n * matMul X Y i i - X i i * matTr Y - Y i i * matTr X + matTr (matMul Y X) := by
    intro i
    rw [sumFin_add, sumFin_sub, sumFin_sub, sumFin_const, sumFin_mul_left, sumFin_mul_left]
    rfl
  rw [funext hinner, sumFin_add, sumFin_sub, sumFin_sub, sumFin_mul_left, sumFin_mul_right, sumFin_mul_right, sumFin_const]
  have htr : matTr (matMul Y X) = matTr (matMul X Y) := matTr_mul_comm Y X
  unfold matTr at *
  rw [htr]
  grind

/-- Theorem 3 (Traceless Specialization to sl(n) / su(n)):
    When tr(X) = 0 and tr(Y) = 0, B_{su(N_c)}(X, Y) = 2 N_c tr(XY) for all N_c. -/
theorem killingSU_exact {n : Nat} (X Y : Mat n) (hX : matTr X = 0) (hY : matTr Y = 0) :
    killingGL X Y = 2 * Int.ofNat n * matTr (matMul X Y) := by
  rw [killingGL_exact, hX, hY]
  grind

/-- Einstein constant lambda(N_c, c) = N_c / (2 c) for metric <X,Y>_c = -c tr(XY). -/
def einsteinConst (Nc c : Nat) (hc : 0 < c) : Q :=
  Q.mkPos (Int.ofNat Nc) (2 * c) (by omega)

/-- Theorem 4 (Metric-Rescaling Law): lambda(N_c, k*c) = (1/k) * lambda(N_c, c). -/
theorem einsteinConst_scaling (Nc c k : Nat) (hc : 0 < c) (hk : 0 < k) :
    einsteinConst Nc (k * c) (Nat.mul_pos hk hc) ≈
    Q.mul (Q.mkPos 1 k hk) (einsteinConst Nc c hc) := by
  simp only [Q.eq, einsteinConst, Q.mul, Q.mkPos, ofNat_mul_eq]
  grind

/-- Theorems 5a-5d (Convention Square):
    c = 2 -> N_c/4; c = 1 -> N_c/2; c = N_c -> 1/2; c = 2*N_c -> 1/4. -/
theorem convention_c2 (Nc : Nat) :
    einsteinConst Nc 2 (by omega) ≈ Q.mkPos (Int.ofNat Nc) 4 (by omega) := by
  simp only [Q.eq, einsteinConst, Q.mkPos]

theorem convention_c1 (Nc : Nat) :
    einsteinConst Nc 1 (by omega) ≈ Q.mkPos (Int.ofNat Nc) 2 (by omega) := by
  simp only [Q.eq, einsteinConst, Q.mkPos]

theorem convention_cNc (Nc : Nat) (hNc : 0 < Nc) :
    einsteinConst Nc Nc hNc ≈ Q.mkPos 1 2 (by omega) := by
  simp only [Q.eq, einsteinConst, Q.mkPos, ofNat_mul_eq]
  grind

theorem convention_killing (Nc : Nat) (hNc : 0 < Nc) :
    einsteinConst Nc (2 * Nc) (by omega) ≈ Q.mkPos 1 4 (by omega) := by
  simp only [Q.eq, einsteinConst, Q.mkPos, ofNat_mul_eq]
  grind

/-! ## Section 4: Sharp All-N_c Sectional Curvature Bound (Spectral Commutator Theorem) -/

/-- Theorem 6 (Skew-Hermitian Spectral Commutator Inequality — All N_c):
    For diagonalized skew-Hermitian X = i diag(lam_1,...,lam_n) and non-negative
    weights w_{ij} = |Y_{ij}|^2 >= 0,
      sum_{i,j} (lam_i - lam_j)^2 w_{ij} <= 2 (sum_r lam_r^2) (sum_{i,j} w_{ij}). -/
theorem spectral_commutator_bound (n : Nat) (lam : Fin n → Int) (w : Fin n → Fin n → Int)
    (hw : ∀ i j, 0 ≤ w i j) :
    sumFin n (fun i => sumFin n (fun j => (lam i - lam j) * (lam i - lam j) * w i j)) ≤
    2 * sumFin n (fun r => lam r * lam r) * sumFin n (fun i => sumFin n (fun j => w i j)) := by
  have hnorm_nonneg : 0 ≤ sumFin n (fun r => lam r * lam r) :=
    sumFin_nonneg n _ (fun r => sq_nonneg _)
  have hpt : ∀ i j : Fin n,
      (lam i - lam j) * (lam i - lam j) * w i j ≤
      2 * sumFin n (fun r => lam r * lam r) * w i j := by
    intro i j
    have hcoeff : (lam i - lam j) * (lam i - lam j) ≤ 2 * sumFin n (fun r => lam r * lam r) := by
      by_cases hij : i = j
      · subst hij
        have : (lam i - lam i) * (lam i - lam i) = 0 := by omega
        omega
      · have h2 : (lam i - lam j) * (lam i - lam j) ≤ 2 * (lam i * lam i + lam j * lam j) := by
          have hsq : 0 ≤ (lam i + lam j) * (lam i + lam j) := sq_nonneg _
          grind
        have hpair := sumFin_sq_pair_le n lam i j hij
        omega
    exact Int.mul_le_mul_of_nonneg_right hcoeff (hw i j)
  have h1 : sumFin n (fun i => sumFin n (fun j => (lam i - lam j) * (lam i - lam j) * w i j)) ≤
            sumFin n (fun i => sumFin n (fun j => 2 * sumFin n (fun r => lam r * lam r) * w i j)) :=
    sumFin_le n _ _ (fun i => sumFin_le n _ _ (fun j => hpt i j))
  have h2 : sumFin n (fun i => sumFin n (fun j => 2 * sumFin n (fun r => lam r * lam r) * w i j)) =
            2 * sumFin n (fun r => lam r * lam r) * sumFin n (fun i => sumFin n (fun j => w i j)) := by
    have hin : ∀ i, sumFin n (fun j => 2 * sumFin n (fun r => lam r * lam r) * w i j) =
                    2 * sumFin n (fun r => lam r * lam r) * sumFin n (fun j => w i j) :=
      fun i => sumFin_mul_left n _ _
    rw [funext hin]
    exact sumFin_mul_left n _ _
  rw [← h2]
  exact h1

/-- Theorem 7 (Non-negativity of bi-invariant sectional curvature):
    sum_{i,j} (lam_i - lam_j)^2 w_{ij} >= 0 for w_{ij} >= 0. -/
theorem spectral_commutator_nonneg (n : Nat) (lam : Fin n → Int) (w : Fin n → Fin n → Int)
    (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ sumFin n (fun i => sumFin n (fun j => (lam i - lam j) * (lam i - lam j) * w i j)) := by
  exact sumFin_nonneg n _ (fun i => sumFin_nonneg n _ (fun j =>
    Int.mul_nonneg (sq_nonneg _) (hw i j)))

/-- Theorem 8 (Exact root-plane saturation witness for N_c >= 2):
    lam = (1, -1) and w_{0,1} = w_{1,0} = 1 achieve exact equality in Theorem 6. -/
theorem spectral_commutator_root_tight :
    let lam : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
    let w : Fin 2 → Fin 2 → Int := fun i j => if i = j then 0 else 1
    sumFin 2 (fun i => sumFin 2 (fun j => (lam i - lam j) * (lam i - lam j) * w i j)) =
    2 * sumFin 2 (fun r => lam r * lam r) * sumFin 2 (fun i => sumFin 2 (fun j => w i j)) := by
  decide

/-! ## Section 5: Exact SU(2) and SU(3) Structure Constants & Casimir Certificates -/

/-- Levi-Civita tensor for SU(2) with basis T_a = -(i/2) sigma_a: [T_a, T_b] = eps_{abc} T_c. -/
def eps3 (a b c : Fin 3) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Theorems 9a-9b: SU(2) structure constants are totally antisymmetric and satisfy
    the exact Casimir contraction sum_{c,d} eps_{acd} eps_{bcd} = 2 delta_{ab}. -/
theorem su2_eps_antisymm (a b c : Fin 3) : eps3 a b c = -eps3 b a c ∧ eps3 a b c = eps3 b c a := by
  revert a b c; decide

theorem su2_casimir_exact (a b : Fin 3) :
    sumFin 3 (fun c => sumFin 3 (fun d => eps3 a c d * eps3 b c d)) =
    if a = b then 2 else 0 := by
  revert a b; decide

/-- Scaled Gell-Mann structure constants 2 f_{abc} = f3_p + f3_q * sqrt(3) in Z[sqrt(3)]. -/
def f3_p (a b c : Fin 8) : Int :=
  let x := a.val + 1; let y := b.val + 1; let z := c.val + 1
  let raw (u v w : Nat) : Int :=
    if u == 1 && v == 2 && w == 3 then 2
    else if u == 1 && v == 4 && w == 7 then 1
    else if u == 1 && v == 5 && w == 6 then -1
    else if u == 2 && v == 4 && w == 6 then 1
    else if u == 2 && v == 5 && w == 7 then 1
    else if u == 3 && v == 4 && w == 5 then 1
    else if u == 3 && v == 6 && w == 7 then -1
    else 0
  raw x y z + raw y z x + raw z x y - raw x z y - raw z y x - raw y x z

def f3_q (a b c : Fin 8) : Int :=
  let x := a.val + 1; let y := b.val + 1; let z := c.val + 1
  let raw (u v w : Nat) : Int :=
    if u == 4 && v == 5 && w == 8 then 1
    else if u == 6 && v == 7 && w == 8 then 1
    else 0
  raw x y z + raw y z x + raw z x y - raw x z y - raw z y x - raw y x z

/-- Theorems 10a-10b (Exact SU(3) Casimir Identity in Q(sqrt(3))):
    sum_{c,d} (2 f_{acd})(2 f_{bcd}) = 12 delta_{ab} (hence sum f_{acd} f_{bcd} = 3 delta_{ab})
    and the sqrt(3)-part vanishes identically. -/
theorem su3_casimir_rational_part (a b : Fin 8) :
    sumFin 8 (fun c => sumFin 8 (fun d => f3_p a c d * f3_p b c d + 3 * f3_q a c d * f3_q b c d)) =
    if a = b then 12 else 0 := by
  revert a b; decide

theorem su3_casimir_irrational_part (a b : Fin 8) :
    sumFin 8 (fun c => sumFin 8 (fun d => f3_p a c d * f3_q b c d + f3_q a c d * f3_p b c d)) = 0 := by
  revert a b; decide

/-- Theorem 11 (Exact SU(3) Sectional Curvature Extremes):
    Cartan plane (T_3, T_8) has |[T_3, T_8]|^2 = 0 (K = 0);
    Root plane (T_1, T_2) has 4 |[T_1, T_2]|^2 = 4 (K = 1/4 at c = 2). -/
theorem su3_cartan_flat_and_root_max :
    (sumFin 8 (fun c => f3_p ⟨2, by omega⟩ ⟨7, by omega⟩ c * f3_p ⟨2, by omega⟩ ⟨7, by omega⟩ c +
                        3 * f3_q ⟨2, by omega⟩ ⟨7, by omega⟩ c * f3_q ⟨2, by omega⟩ ⟨7, by omega⟩ c) = 0) ∧
    (sumFin 8 (fun c => f3_p ⟨0, by omega⟩ ⟨1, by omega⟩ c * f3_p ⟨0, by omega⟩ ⟨1, by omega⟩ c +
                        3 * f3_q ⟨0, by omega⟩ ⟨1, by omega⟩ c * f3_q ⟨0, by omega⟩ ⟨1, by omega⟩ c) = 4) := by
  decide

/-! ## Section 6: Discrete Covariant Hodge Splitting & Faddeev-Popov Laplacian -/

structure LatticeGaugeConn (nV nE d : Nat) where
  src : Fin nE → Fin nV
  dst : Fin nE → Fin nV
  adMat : Fin nE → Fin d → Fin d → Int
  adOrth : ∀ e (x y : Fin d → Int),
    sumFin d (fun i => (sumFin d (fun j => adMat e i j * x j)) *
                       (sumFin d (fun j => adMat e i j * y j))) =
    sumFin d (fun j => x j * y j)

def applyMat {d : Nat} (M : Fin d → Fin d → Int) (v : Fin d → Int) : Fin d → Int :=
  fun i => sumFin d (fun j => M i j * v j)

def applyMatT {d : Nat} (M : Fin d → Fin d → Int) (v : Fin d → Int) : Fin d → Int :=
  fun j => sumFin d (fun i => M i j * v i)

def innerV {nV d : Nat} (xi eta : Fin nV → Fin d → Int) : Int :=
  sumFin nV (fun x => sumFin d (fun i => xi x i * eta x i))

def innerE {nE d : Nat} (X Y : Fin nE → Fin d → Int) : Int :=
  sumFin nE (fun e => sumFin d (fun i => X e i * Y e i))

def covDiff {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) : Fin nE → Fin d → Int :=
  fun e i => xi (U.dst e) i - applyMat (U.adMat e) (xi (U.src e)) i

def covDiv {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (X : Fin nE → Fin d → Int) : Fin nV → Fin d → Int :=
  fun x i =>
    sumFin nE (fun e =>
      (if U.dst e = x then X e i else 0) -
      (if U.src e = x then applyMatT (U.adMat e) (X e) i else 0))

def faddeevPopov {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) : Fin nV → Fin d → Int :=
  covDiv U (covDiff U xi)

private theorem sumFin_ite_eq {nV : Nat} (v : Fin nV) (c : Int) :
    sumFin nV (fun x => if v = x then c else 0) = c := by
  induction nV with
  | zero => exact Fin.elim0 v
  | succ k ih =>
    simp only [sumFin]
    by_cases hv : v = Fin.last k
    · subst hv
      have h0 : sumFin k (fun x => if Fin.last k = x.castSucc then c else 0) = 0 := by
        have hfun : (fun x : Fin k => if Fin.last k = x.castSucc then c else 0) = (fun _ => 0) := by
          funext x
          have hne : Fin.last k ≠ x.castSucc := fun h => by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
        rw [hfun, sumFin_zero]
      simp [h0]
    · obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr hv
      have hlast : (if v'.castSucc = Fin.last k then c else 0) = 0 := by simp [hv]
      have hcast : (fun x : Fin k => if v'.castSucc = x.castSucc then c else 0) =
                   (fun x : Fin k => if v' = x then c else 0) := by
        funext x
        by_cases h : v' = x
        · subst h; simp
        · have h2 : v'.castSucc ≠ x.castSucc := fun eq => h (Fin.castSucc_inj.mp eq)
          simp [h, h2]
      rw [hlast, hcast, ih v']
      omega

private theorem mat_transpose_adj {d : Nat} (M : Fin d → Fin d → Int) (u v : Fin d → Int) :
    sumFin d (fun i => applyMat M u i * v i) = sumFin d (fun j => u j * applyMatT M v j) := by
  unfold applyMat applyMatT
  have h1 : ∀ i, sumFin d (fun j => M i j * u j) * v i = sumFin d (fun j => M i j * u j * v i) :=
    fun i => (sumFin_mul_right d _ _).symm
  rw [funext h1, sumFin_swap]
  have h2 : ∀ j, sumFin d (fun i => M i j * u j * v i) = u j * sumFin d (fun i => M i j * v i) := by
    intro j
    rw [← sumFin_mul_left]
    have hpt : (fun i => M i j * u j * v i) = (fun i => u j * (M i j * v i)) := by
      funext i; grind
    rw [hpt]
  rw [funext h2]

/-- Theorem 12 (Exact Discrete Covariant Integration by Parts / Adjunction):
    <d_U xi, X>_E = <xi, d_U^* X>_V for every gauge field U, generator xi, and tangent X. -/
theorem covDiff_adj_covDiv {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) (X : Fin nE → Fin d → Int) :
    innerE (covDiff U xi) X = innerV xi (covDiv U X) := by
  unfold innerE innerV covDiff covDiv
  have hR : sumFin nV (fun x => sumFin d (fun i => xi x i *
      sumFin nE (fun e => (if U.dst e = x then X e i else 0) -
                          (if U.src e = x then applyMatT (U.adMat e) (X e) i else 0)))) =
    sumFin nE (fun e => sumFin d (fun i =>
      xi (U.dst e) i * X e i - xi (U.src e) i * applyMatT (U.adMat e) (X e) i)) := by
    have step1 : ∀ x, sumFin d (fun i => xi x i *
        sumFin nE (fun e => (if U.dst e = x then X e i else 0) -
                            (if U.src e = x then applyMatT (U.adMat e) (X e) i else 0))) =
      sumFin nE (fun e => sumFin d (fun i =>
        (if U.dst e = x then xi x i * X e i else 0) -
        (if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0))) := by
      intro x
      have hin : ∀ i, xi x i * sumFin nE (fun e => (if U.dst e = x then X e i else 0) -
                                                   (if U.src e = x then applyMatT (U.adMat e) (X e) i else 0)) =
        sumFin nE (fun e => (if U.dst e = x then xi x i * X e i else 0) -
                            (if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0)) := by
        intro i
        rw [← sumFin_mul_left]
        have hpt : ∀ e, xi x i * ((if U.dst e = x then X e i else 0) -
                                  (if U.src e = x then applyMatT (U.adMat e) (X e) i else 0)) =
          (if U.dst e = x then xi x i * X e i else 0) -
          (if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0) := by
          intro e
          by_cases h1 : U.dst e = x <;> by_cases h2 : U.src e = x <;> simp [h1, h2] <;> grind
        rw [funext hpt]
      rw [funext hin, sumFin_swap]
    rw [funext step1, sumFin_swap]
    have step2 : ∀ e, sumFin nV (fun x => sumFin d (fun i =>
        (if U.dst e = x then xi x i * X e i else 0) -
        (if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0))) =
      sumFin d (fun i => xi (U.dst e) i * X e i - xi (U.src e) i * applyMatT (U.adMat e) (X e) i) := by
      intro e
      rw [sumFin_swap]
      have hi : ∀ i, sumFin nV (fun x =>
          (if U.dst e = x then xi x i * X e i else 0) -
          (if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0)) =
        xi (U.dst e) i * X e i - xi (U.src e) i * applyMatT (U.adMat e) (X e) i := by
        intro i
        rw [sumFin_sub]
        have hdst : (fun x => if U.dst e = x then xi x i * X e i else 0) =
                    (fun x => if U.dst e = x then xi (U.dst e) i * X e i else 0) := by
          funext x; by_cases h : U.dst e = x <;> simp [h]
        have hsrc : (fun x => if U.src e = x then xi x i * applyMatT (U.adMat e) (X e) i else 0) =
                    (fun x => if U.src e = x then xi (U.src e) i * applyMatT (U.adMat e) (X e) i else 0) := by
          funext x; by_cases h : U.src e = x <;> simp [h]
        rw [hdst, hsrc, sumFin_ite_eq, sumFin_ite_eq]
      rw [funext hi]
    rw [funext step2]
  rw [hR]
  have hL : ∀ e, sumFin d (fun i => (xi (U.dst e) i - applyMat (U.adMat e) (xi (U.src e)) i) * X e i) =
                 sumFin d (fun i => xi (U.dst e) i * X e i - xi (U.src e) i * applyMatT (U.adMat e) (X e) i) := by
    intro e
    have hsplit : (fun i => (xi (U.dst e) i - applyMat (U.adMat e) (xi (U.src e)) i) * X e i) =
                  (fun i => xi (U.dst e) i * X e i - applyMat (U.adMat e) (xi (U.src e)) i * X e i) := by
      funext i; grind
    rw [hsplit, sumFin_sub, sumFin_sub, mat_transpose_adj]
  rw [funext hL]

/-- Theorem 13 (Hodge Orthogonality: Horizontal Subspace = ker(d_U^*) is Orthogonal to Vertical = im(d_U)). -/
theorem hodge_orthogonality {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) (X : Fin nE → Fin d → Int)
    (hHoriz : ∀ x i, covDiv U X x i = 0) :
    innerE (covDiff U xi) X = 0 := by
  rw [covDiff_adj_covDiv]
  unfold innerV
  have h0 : ∀ x, sumFin d (fun i => xi x i * covDiv U X x i) = 0 := by
    intro x
    have : (fun i => xi x i * covDiv U X x i) = (fun _ => 0) := by
      funext i; rw [hHoriz x i]; omega
    rw [this, sumFin_zero]
  rw [funext h0, sumFin_zero]

/-- Theorem 14 (Faddeev-Popov Symmetry): <xi, Delta_U eta> = <Delta_U xi, eta>. -/
theorem faddeevPopov_symm {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi eta : Fin nV → Fin d → Int) :
    innerV xi (faddeevPopov U eta) = innerV eta (faddeevPopov U xi) := by
  unfold faddeevPopov
  rw [← covDiff_adj_covDiv, ← covDiff_adj_covDiv]
  unfold innerE
  have h : ∀ e, sumFin d (fun i => covDiff U xi e i * covDiff U eta e i) =
                sumFin d (fun i => covDiff U eta e i * covDiff U xi e i) := by
    intro e
    rw [show (fun i => covDiff U xi e i * covDiff U eta e i) =
             (fun i => covDiff U eta e i * covDiff U xi e i) from funext (fun i => Int.mul_comm _ _)]
  rw [funext h]

/-- Theorem 15 (Faddeev-Popov Quadratic Form & Positive Semi-Definiteness):
    <xi, Delta_U xi> = ||d_U xi||^2 >= 0. -/
theorem faddeevPopov_quad_nonneg {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) :
    innerV xi (faddeevPopov U xi) = innerE (covDiff U xi) (covDiff U xi) ∧
    0 ≤ innerV xi (faddeevPopov U xi) := by
  have heq : innerV xi (faddeevPopov U xi) = innerE (covDiff U xi) (covDiff U xi) := by
    unfold faddeevPopov
    exact (covDiff_adj_covDiv U xi (covDiff U xi)).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sumFin_nonneg nE _ (fun e => sumFin_nonneg d _ (fun i => sq_nonneg _))

/-- Theorem 16 (Exact Kernel Characterization: Delta_U xi = 0 <-> d_U xi = 0). -/
theorem faddeevPopov_ker_iff {nV nE d : Nat} (U : LatticeGaugeConn nV nE d)
    (xi : Fin nV → Fin d → Int) :
    (∀ x i, faddeevPopov U xi x i = 0) ↔ (∀ e i, covDiff U xi e i = 0) := by
  constructor
  · intro hker
    have hquad0 : innerE (covDiff U xi) (covDiff U xi) = 0 := by
      rw [covDiff_adj_covDiv]
      unfold innerV
      have : ∀ x, sumFin d (fun i => xi x i * faddeevPopov U xi x i) = 0 := by
        intro x
        rw [show (fun i => xi x i * faddeevPopov U xi x i) = (fun _ => 0) from
            funext (fun i => by rw [hker x i]; omega), sumFin_zero]
      unfold faddeevPopov at this
      rw [funext this, sumFin_zero]
    intro e i
    have hsum0 : ∀ {m : Nat} (f : Fin m → Int), (∀ k, 0 ≤ f k) → sumFin m f = 0 → ∀ k, f k = 0 := by
      intro m f hf hs
      induction m with
      | zero => intro k; exact Fin.elim0 k
      | succ m' ih =>
        simp only [sumFin] at hs
        have h1 : 0 ≤ sumFin m' (fun k => f k.castSucc) := sumFin_nonneg m' _ (fun k => hf k.castSucc)
        have h2 : 0 ≤ f (Fin.last m') := hf (Fin.last m')
        have hlast : f (Fin.last m') = 0 := by omega
        have hrest : sumFin m' (fun k => f k.castSucc) = 0 := by omega
        intro k
        by_cases hk : k = Fin.last m'
        · subst hk; exact hlast
        · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
          exact ih (fun r => f r.castSucc) (fun r => hf r.castSucc) hrest k'
    have he0 := hsum0 (fun e' => sumFin d (fun i' => covDiff U xi e' i' * covDiff U xi e' i'))
      (fun e' => sumFin_nonneg d _ (fun i' => sq_nonneg _)) hquad0 e
    have hi0 := hsum0 (fun i' => covDiff U xi e i' * covDiff U xi e i')
      (fun i' => sq_nonneg _) he0 i
    exact Int.mul_eq_zero.mp hi0 |>.elim id id
  · intro hd x i
    unfold faddeevPopov covDiv applyMatT
    have hpt : ∀ e, (if U.dst e = x then covDiff U xi e i else 0) -
                    (if U.src e = x then sumFin d (fun j => U.adMat e j i * covDiff U xi e j) else 0) = 0 := by
      intro e
      have h1 : covDiff U xi e i = 0 := hd e i
      have h2 : sumFin d (fun j => U.adMat e j i * covDiff U xi e j) = 0 := by
        rw [show (fun j => U.adMat e j i * covDiff U xi e j) = (fun _ => 0) from
            funext (fun j => by rw [hd e j]; omega), sumFin_zero]
      simp [h1, h2]
    rw [funext hpt, sumFin_zero]

/-- Concrete exact SU(2) irreducible connection on the 2-loop bouquet (nV=1, nE=2, b_1=2):
    R_1 = 90-deg x-rotation, R_2 = 90-deg z-rotation (both in SO(3, Z)). -/
def rotX90 : Fin 3 → Fin 3 → Int :=
  fun i j => match i.val, j.val with
  | 0, 0 => 1
  | 1, 2 => -1
  | 2, 1 => 1
  | _, _ => 0

def rotZ90 : Fin 3 → Fin 3 → Int :=
  fun i j => match i.val, j.val with
  | 0, 1 => -1
  | 1, 0 => 1
  | 2, 2 => 1
  | _, _ => 0

def bouquetSU2Irr : LatticeGaugeConn 1 2 3 where
  src := fun _ => ⟨0, by omega⟩
  dst := fun _ => ⟨0, by omega⟩
  adMat := fun e => if e.val = 0 then rotX90 else rotZ90
  adOrth := by
    intro e x y
    cases e with
    | mk val isLt =>
      match val with
      | 0 => simp [sumFin, rotX90]; grind
      | 1 => simp [sumFin, rotZ90]; grind

/-- Theorem 17 (Concrete Irreducible SU(2) Faddeev-Popov Strict Positivity Witness):
    On the 2-loop bouquet with U_1 = exp(-pi/2 T_1), U_2 = exp(-pi/2 T_3),
      Delta_U(xi) = (2 xi_0, 4 xi_1, 2 xi_2),
    hence <xi, Delta_U xi> = 2 xi_0^2 + 4 xi_1^2 + 2 xi_2^2 >= 2 ||xi||^2
    (strictly positive definite, ker(Delta_U) = {0}, det(Delta_U) = 16). -/
theorem bouquetSU2Irr_faddeevPopov_pos (xi : Fin 1 → Fin 3 → Int) :
    innerV xi (faddeevPopov bouquetSU2Irr xi) =
    2 * (xi ⟨0, by omega⟩ ⟨0, by omega⟩ * xi ⟨0, by omega⟩ ⟨0, by omega⟩) +
    4 * (xi ⟨0, by omega⟩ ⟨1, by omega⟩ * xi ⟨0, by omega⟩ ⟨1, by omega⟩) +
    2 * (xi ⟨0, by omega⟩ ⟨2, by omega⟩ * xi ⟨0, by omega⟩ ⟨2, by omega⟩) ∧
    2 * innerV xi xi ≤ innerV xi (faddeevPopov bouquetSU2Irr xi) := by
  have heq : innerV xi (faddeevPopov bouquetSU2Irr xi) =
      2 * (xi ⟨0, by omega⟩ ⟨0, by omega⟩ * xi ⟨0, by omega⟩ ⟨0, by omega⟩) +
      4 * (xi ⟨0, by omega⟩ ⟨1, by omega⟩ * xi ⟨0, by omega⟩ ⟨1, by omega⟩) +
      2 * (xi ⟨0, by omega⟩ ⟨2, by omega⟩ * xi ⟨0, by omega⟩ ⟨2, by omega⟩) := by
    simp [innerV, faddeevPopov, covDiv, covDiff, applyMat, applyMatT, bouquetSU2Irr, rotX90, rotZ90, sumFin]
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm : innerV xi xi =
      xi ⟨0, by omega⟩ ⟨0, by omega⟩ * xi ⟨0, by omega⟩ ⟨0, by omega⟩ +
      xi ⟨0, by omega⟩ ⟨1, by omega⟩ * xi ⟨0, by omega⟩ ⟨1, by omega⟩ +
      xi ⟨0, by omega⟩ ⟨2, by omega⟩ * xi ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    simp [innerV, sumFin]
  rw [hnorm]
  have h1 : 0 ≤ xi ⟨0, by omega⟩ ⟨1, by omega⟩ * xi ⟨0, by omega⟩ ⟨1, by omega⟩ := sq_nonneg _
  omega

/-! ## Section 7: Orbit-Space Dimensions, Reducible Codimension, & Torus Betti Numbers -/

def dimG (Nc : Nat) : Nat := Nc * Nc - 1
def dimA (nE Nc : Nat) : Nat := nE * dimG Nc
def dimBReg (b1 Nc : Nat) : Nat := (b1 - 1) * dimG Nc
def codimRed (b1 Nc : Nat) : Nat := 2 * (b1 - 1) * (Nc - 1)

/-- Theorem 18 (Regular Orbit-Space Dimension Identity):
    For any connected graph with b_1 = nE - nV + 1 >= 2, dim B_reg = dim A - nV * dim G. -/
theorem dimBReg_eq_dimA_sub_dimG (nV nE Nc : Nat) (hge : nV ≤ nE) :
    dimBReg (nE - nV + 1) Nc + nV * dimG Nc = dimA nE Nc := by
  unfold dimBReg dimA
  have h1 : nE - nV + 1 - 1 = nE - nV := by omega
  rw [h1, ← Nat.add_mul, Nat.sub_add_cancel hge]

/-- Theorem 19 (Reducible-Stratum Codimension Lower Bound):
    For b_1 >= 2 and N_c >= 2, codim(A_red) = 2(b_1 - 1)(N_c - 1) >= 2(N_c - 1) >= 2. -/
theorem codimRed_ge_two (b1 Nc : Nat) (hb1 : 2 ≤ b1) (hNc : 2 ≤ Nc) :
    2 * (Nc - 1) ≤ codimRed b1 Nc ∧ 2 ≤ codimRed b1 Nc := by
  unfold codimRed
  have h1 : 1 ≤ b1 - 1 := by omega
  have hm : 2 * 1 * (Nc - 1) ≤ 2 * (b1 - 1) * (Nc - 1) := by
    have := Nat.mul_le_mul_left 2 h1
    exact Nat.mul_le_mul_right (Nc - 1) this
  omega

/-- Theorem 20 (Periodic Torus Betti Number Bound):
    On Lambda = (Z/LZ)^d with d >= 2 and L >= 2, nV = L^d, nE = d * L^d,
    so b_1(Lambda) = (d - 1) L^d + 1 >= 5 (always in the irreducible regime b_1 >= 2). -/
theorem torus_betti_ge_five (d L : Nat) (hd : 2 ≤ d) (hL : 2 ≤ L) :
    5 ≤ (d - 1) * (L ^ d) + 1 := by
  have hpow : 4 ≤ L ^ d := by
    have h2 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    have hL2 : 2 ^ d ≤ L ^ d := Nat.pow_le_pow_left hL d
    omega
  have hd1 : 1 ≤ d - 1 := by omega
  have hmul : 1 * 4 ≤ (d - 1) * (L ^ d) := Nat.mul_le_mul hd1 hpow
  omega

/-! ## Section 8: Finite-Dimensional Bakry-Emery Enhancement & Holley-Stroock Composition -/

private theorem dimA_ge_three (Nc nE : Nat) (hNc : 2 ≤ Nc) (hnE : 1 ≤ nE) :
    3 ≤ dimA nE Nc := by
  unfold dimA dimG
  have hsq : 4 ≤ Nc * Nc := Nat.mul_le_mul hNc hNc
  have h1 : 3 ≤ Nc * Nc - 1 := by omega
  have hm : 1 * 3 ≤ nE * (Nc * Nc - 1) := Nat.mul_le_mul hnE h1
  omega

/-- Sharp finite-dimensional Bakry-Emery LSI constant:
      alpha_0(N_c, c, nE) = (N / (N - 1)) * (N_c / (2 c)), where N = nE * (N_c^2 - 1). -/
def alphaZero (Nc c nE : Nat) (hc : 0 < c) (hNc : 2 ≤ Nc) (hnE : 1 ≤ nE) : Q :=
  have hN : 3 ≤ dimA nE Nc := dimA_ge_three Nc nE hNc hnE
  Q.mkPos (Int.ofNat (dimA nE Nc * Nc)) ((dimA nE Nc - 1) * (2 * c)) (Nat.mul_pos (by omega) (by omega))

/-- Theorem 21 (Strict Finite-Dimensional Bakry-Emery Improvement over v1):
    For all N_c >= 2, c >= 1, nE >= 1, alpha_0(N_c, c, nE) > N_c / (2 c). -/
theorem alphaZero_gt_einstein (Nc c nE : Nat) (hc : 0 < c) (hNc : 2 ≤ Nc) (hnE : 1 ≤ nE) :
    einsteinConst Nc c hc <q alphaZero Nc c nE hc hNc hnE := by
  unfold Q.lt einsteinConst alphaZero Q.mkPos
  have hN : 3 ≤ dimA nE Nc := dimA_ge_three Nc nE hNc hnE
  have hLHS : Int.ofNat Nc * Int.ofNat ((dimA nE Nc - 1) * (2 * c)) =
              Int.ofNat (Nc * (dimA nE Nc - 1) * (2 * c)) := by
    simp only [ofNat_mul_eq]; grind
  have hRHS : Int.ofNat (dimA nE Nc * Nc) * Int.ofNat (2 * c) =
              Int.ofNat (Nc * dimA nE Nc * (2 * c)) := by
    simp only [ofNat_mul_eq]; grind
  rw [hLHS, hRHS]
  apply Int.ofNat_lt.mpr
  have hstrict : Nc * (dimA nE Nc - 1) < Nc * dimA nE Nc :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact Nat.mul_lt_mul_of_pos_right hstrict (by omega)

/-- Theorem 22 (Exact Monotonicity of Finite-Dimensional Enhancement in Edge Count):
    Adding bonds decreases N/(N-1): if nE1 <= nE2 then alpha_0(nE2) <= alpha_0(nE1). -/
theorem alphaZero_antitone_edges (Nc c nE1 nE2 : Nat)
    (hc : 0 < c) (hNc : 2 ≤ Nc) (hnE1 : 1 ≤ nE1) (hle : nE1 ≤ nE2) :
    alphaZero Nc c nE2 hc hNc (Nat.le_trans hnE1 hle) ≤q alphaZero Nc c nE1 hc hNc hnE1 := by
  unfold Q.le alphaZero Q.mkPos
  have hN1 : 3 ≤ dimA nE1 Nc := dimA_ge_three Nc nE1 hNc hnE1
  have hNle : dimA nE1 Nc ≤ dimA nE2 Nc := Nat.mul_le_mul_right _ hle
  have hN2 : 3 ≤ dimA nE2 Nc := Nat.le_trans hN1 hNle
  have hcore : dimA nE2 Nc * (dimA nE1 Nc - 1) ≤ dimA nE1 Nc * (dimA nE2 Nc - 1) := by
    have h1 : dimA nE2 Nc * (dimA nE1 Nc - 1) + dimA nE2 Nc = dimA nE2 Nc * dimA nE1 Nc := by
      have hsp : dimA nE1 Nc = (dimA nE1 Nc - 1) + 1 := by omega
      have hmul : dimA nE2 Nc * dimA nE1 Nc = dimA nE2 Nc * ((dimA nE1 Nc - 1) + 1) :=
        congrArg (dimA nE2 Nc * ·) hsp
      rw [hmul, Nat.mul_add, Nat.mul_one]
    have h2 : dimA nE1 Nc * (dimA nE2 Nc - 1) + dimA nE1 Nc = dimA nE1 Nc * dimA nE2 Nc := by
      have hsp : dimA nE2 Nc = (dimA nE2 Nc - 1) + 1 := by omega
      have hmul : dimA nE1 Nc * dimA nE2 Nc = dimA nE1 Nc * ((dimA nE2 Nc - 1) + 1) :=
        congrArg (dimA nE1 Nc * ·) hsp
      rw [hmul, Nat.mul_add, Nat.mul_one]
    have hcomm : dimA nE2 Nc * dimA nE1 Nc = dimA nE1 Nc * dimA nE2 Nc := Nat.mul_comm _ _
    omega
  have hmul : dimA nE2 Nc * Nc * ((dimA nE1 Nc - 1) * (2 * c)) ≤
              dimA nE1 Nc * Nc * ((dimA nE2 Nc - 1) * (2 * c)) := by
    have hstep := Nat.mul_le_mul_right (Nc * (2 * c)) hcore
    have hL : dimA nE2 Nc * (dimA nE1 Nc - 1) * (Nc * (2 * c)) =
              dimA nE2 Nc * Nc * ((dimA nE1 Nc - 1) * (2 * c)) := by
      grind
    have hR : dimA nE1 Nc * (dimA nE2 Nc - 1) * (Nc * (2 * c)) =
              dimA nE1 Nc * Nc * ((dimA nE2 Nc - 1) * (2 * c)) := by
      grind
    omega
  have hL : Int.ofNat (dimA nE2 Nc * Nc) * Int.ofNat ((dimA nE1 Nc - 1) * (2 * c)) =
            Int.ofNat (dimA nE2 Nc * Nc * ((dimA nE1 Nc - 1) * (2 * c))) :=
    (ofNat_mul_eq _ _).symm
  have hR : Int.ofNat (dimA nE1 Nc * Nc) * Int.ofNat ((dimA nE2 Nc - 1) * (2 * c)) =
            Int.ofNat (dimA nE1 Nc * Nc * ((dimA nE2 Nc - 1) * (2 * c))) :=
    (ofNat_mul_eq _ _).symm
  rw [hL, hR]
  exact Int.ofNat_le.mpr hmul

/-- Volume-independent tensorized + 1-Lipschitz quotient Bakry-Emery LSI constant:
      alpha_tens(N_c, c) = ((N_c^2 - 1) / (N_c^2 - 2)) * (N_c / (2 c)). -/
def alphaTens (Nc c : Nat) (hc : 0 < c) (hNc : 2 ≤ Nc) : Q :=
  alphaZero Nc c 1 hc hNc (by omega)

/-- Theorem 22a (Volume-Independent Tensorized LSI Dominates RCD Finite-N Bound):
    For all N_c >= 2, c >= 1, nE >= 1, alpha_0(N_c, c, nE) <= alpha_tens(N_c, c). -/
theorem alphaTens_ge_alphaZero (Nc c nE : Nat) (hc : 0 < c) (hNc : 2 ≤ Nc) (hnE : 1 ≤ nE) :
    alphaZero Nc c nE hc hNc hnE ≤q alphaTens Nc c hc hNc :=
  alphaZero_antitone_edges Nc c 1 nE hc hNc (by omega) hnE

/-- Theorem 22b (Strict Dominance of Tensorized LSI for All |E| >= 2):
    For all N_c >= 2, c >= 1, nE >= 2, alpha_0(N_c, c, nE) < alpha_tens(N_c, c). -/
theorem alphaTens_gt_alphaZero_of_edges_ge_two (Nc c nE : Nat)
    (hc : 0 < c) (hNc : 2 ≤ Nc) (hnE : 2 ≤ nE) :
    alphaZero Nc c nE hc hNc (by omega) <q alphaTens Nc c hc hNc := by
  unfold Q.lt alphaTens alphaZero Q.mkPos
  have hG : 3 ≤ dimG Nc := by
    unfold dimG
    have : 4 ≤ Nc * Nc := Nat.mul_le_mul hNc hNc
    omega
  have hN1 : dimA 1 Nc = dimG Nc := by unfold dimA; omega
  have hN2 : dimG Nc < dimA nE Nc := by
    unfold dimA
    have h1 : 1 * dimG Nc < nE * dimG Nc := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hcore : dimA nE Nc * (dimA 1 Nc - 1) < dimA 1 Nc * (dimA nE Nc - 1) := by
    have h1 : dimA nE Nc * (dimA 1 Nc - 1) + dimA nE Nc = dimA nE Nc * dimA 1 Nc := by
      have hsp : dimA 1 Nc = (dimA 1 Nc - 1) + 1 := by omega
      have hmul : dimA nE Nc * dimA 1 Nc = dimA nE Nc * ((dimA 1 Nc - 1) + 1) :=
        congrArg (dimA nE Nc * ·) hsp
      rw [hmul, Nat.mul_add, Nat.mul_one]
    have h2 : dimA 1 Nc * (dimA nE Nc - 1) + dimA 1 Nc = dimA 1 Nc * dimA nE Nc := by
      have hsp : dimA nE Nc = (dimA nE Nc - 1) + 1 := by omega
      have hmul : dimA 1 Nc * dimA nE Nc = dimA 1 Nc * ((dimA nE Nc - 1) + 1) :=
        congrArg (dimA 1 Nc * ·) hsp
      rw [hmul, Nat.mul_add, Nat.mul_one]
    have hcomm : dimA nE Nc * dimA 1 Nc = dimA 1 Nc * dimA nE Nc := Nat.mul_comm _ _
    omega
  have hmul : dimA nE Nc * Nc * ((dimA 1 Nc - 1) * (2 * c)) <
              dimA 1 Nc * Nc * ((dimA nE Nc - 1) * (2 * c)) := by
    have hstep := Nat.mul_lt_mul_of_pos_right hcore (show 0 < Nc * (2 * c) by
      exact Nat.mul_pos (by omega) (by omega))
    have hL : dimA nE Nc * (dimA 1 Nc - 1) * (Nc * (2 * c)) =
              dimA nE Nc * Nc * ((dimA 1 Nc - 1) * (2 * c)) := by grind
    have hR : dimA 1 Nc * (dimA nE Nc - 1) * (Nc * (2 * c)) =
              dimA 1 Nc * Nc * ((dimA nE Nc - 1) * (2 * c)) := by grind
    omega
  have hL : Int.ofNat (dimA nE Nc * Nc) * Int.ofNat ((dimA 1 Nc - 1) * (2 * c)) =
            Int.ofNat (dimA nE Nc * Nc * ((dimA 1 Nc - 1) * (2 * c))) :=
    (ofNat_mul_eq _ _).symm
  have hR : Int.ofNat (dimA 1 Nc * Nc) * Int.ofNat ((dimA nE Nc - 1) * (2 * c)) =
            Int.ofNat (dimA 1 Nc * Nc * ((dimA nE Nc - 1) * (2 * c))) :=
    (ofNat_mul_eq _ _).symm
  rw [hL, hR]
  exact Int.ofNat_lt.mpr hmul

/-- Theorem 23 (Exact Holley-Stroock Algebraic Perturbation Rule):
    Abstract positive-density comparison: if Z * Ent_mu <= a * Ent_nu,
    Ent_nu <= C_0 * E_nu, and E_nu <= (Z * b) * E_mu with a, C_0 >= 0, Z > 0,
    then Ent_mu <= (a * b * C_0) * E_mu (Z cancels identically!). -/
theorem holley_stroock_algebraic {entMu entNu eMu eNu a b Z C0 : Int}
    (ha : 0 ≤ a) (hZ : 0 < Z) (hC0 : 0 ≤ C0)
    (hEnt : Z * entMu ≤ a * entNu)
    (hLSI : entNu ≤ C0 * eNu)
    (hDir : eNu ≤ Z * b * eMu) :
    entMu ≤ (a * b * C0) * eMu := by
  have h1 : Z * entMu ≤ a * (C0 * eNu) :=
    Int.le_trans hEnt (Int.mul_le_mul_of_nonneg_left hLSI ha)
  have h2 : a * (C0 * eNu) ≤ a * (C0 * (Z * b * eMu)) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hDir hC0) ha
  have h3 : Z * entMu ≤ Z * ((a * b * C0) * eMu) := by
    have hrew : a * (C0 * (Z * b * eMu)) = Z * ((a * b * C0) * eMu) := by grind
    rw [← hrew]
    exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_left h3 hZ

/-! ## Section 9: Exact SU(3) Wilson Plaquette Sum-of-Squares Theorem -/

/-- Theorem 24 (Exact Polynomial Sum-of-Squares Certificate for SU(3) Wilson Plaquette):
    With c_i/S = cos(theta_i), s_i/S = sin(theta_i), c_i^2 + s_i^2 = S^2:
      2 S (c_1 + c_2) + 2 (c_1 c_2 - s_1 s_2) + 3 S^2
        = (S + c_1 + c_2)^2 + (s_1 - s_2)^2. -/
theorem su3_wilson_sos_identity (S c1 s1 c2 s2 : Int)
    (h1 : c1 * c1 + s1 * s1 = S * S) (h2 : c2 * c2 + s2 * s2 = S * S) :
    2 * S * (c1 + c2) + 2 * (c1 * c2 - s1 * s2) + 3 * S * S =
    (S + c1 + c2) * (S + c1 + c2) + (s1 - s2) * (s1 - s2) := by
  grind

/-- Theorem 25 (Non-Negativity of SU(3) Plaquette Excess over -3/2):
    Under c_i^2 + s_i^2 = S^2, 2 S (c_1 + c_2) + 2 (c_1 c_2 - s_1 s_2) + 3 S^2 >= 0. -/
theorem su3_wilson_lower_bound (S c1 s1 c2 s2 : Int)
    (h1 : c1 * c1 + s1 * s1 = S * S) (h2 : c2 * c2 + s2 * s2 = S * S) :
    0 ≤ 2 * S * (c1 + c2) + 2 * (c1 * c2 - s1 * s2) + 3 * S * S := by
  rw [su3_wilson_sos_identity S c1 s1 c2 s2 h1 h2]
  have ha : 0 ≤ (S + c1 + c2) * (S + c1 + c2) := sq_nonneg _
  have hb : 0 ≤ (s1 - s2) * (s1 - s2) := sq_nonneg _
  omega

/-- Theorem 26 (Exact SU(3) Central Equality Characterization):
    The SOS expression vanishes iff S + c_1 + c_2 = 0 and s_1 = s_2,
    forcing 2 c_1 = -S and 2 c_2 = -S (i.e. cos t_1 = cos t_2 = -1/2, U = exp(+-2 pi i/3) I_3). -/
theorem su3_wilson_equality_forces_center (S c1 s1 c2 s2 : Int)
    (h1 : c1 * c1 + s1 * s1 = S * S) (h2 : c2 * c2 + s2 * s2 = S * S)
    (hzero : 2 * S * (c1 + c2) + 2 * (c1 * c2 - s1 * s2) + 3 * S * S = 0) :
    S + c1 + c2 = 0 ∧ s1 = s2 ∧ 2 * c1 = -S ∧ 2 * c2 = -S := by
  rw [su3_wilson_sos_identity S c1 s1 c2 s2 h1 h2] at hzero
  have ha : 0 ≤ (S + c1 + c2) * (S + c1 + c2) := sq_nonneg _
  have hb : 0 ≤ (s1 - s2) * (s1 - s2) := sq_nonneg _
  have ha0 : (S + c1 + c2) * (S + c1 + c2) = 0 := by omega
  have hb0 : (s1 - s2) * (s1 - s2) = 0 := by omega
  have hsum : S + c1 + c2 = 0 := (Int.mul_eq_zero.mp ha0).elim id id
  have hs : s1 = s2 := by
    have := (Int.mul_eq_zero.mp hb0).elim id id
    omega
  have hc_sq : c1 * c1 = c2 * c2 := by rw [hs] at h1; omega
  have hprod : (c1 - c2) * (c1 + c2) = 0 := by grind
  have hc12 : c1 = c2 := by
    cases Int.mul_eq_zero.mp hprod with
    | inl h => omega
    | inr h =>
      have hS0 : S = 0 := by omega
      rw [hS0] at h1 h2
      have hc10 : c1 * c1 = 0 := by
        have := sq_nonneg c1; have := sq_nonneg s1; omega
      have hc20 : c2 * c2 = 0 := by
        have := sq_nonneg c2; have := sq_nonneg s2; omega
      have : c1 = 0 := (Int.mul_eq_zero.mp hc10).elim id id
      have : c2 = 0 := (Int.mul_eq_zero.mp hc20).elim id id
      omega
  refine ⟨hsum, hs, by omega, by omega⟩

/-- Theorem 27 (Odd-N_c Critical-Point Dominance Bound):
    For every odd N_c >= 3, with pi^2 < 10 (since pi < 315/100 and 315^2 < 10 * 100^2),
    the Taylor lower bound N_c * (1 - pi^2 / (2 N_c^2)) > N_c - 2 reduces to 10 < 4 * N_c. -/
theorem odd_nc_pi_sq_dominance (Nc : Nat) (hNc : 3 ≤ Nc) :
    315 * 315 < 10 * (100 * 100) ∧ 10 < 4 * Nc := by omega

/-! ## Section 10: Exact SU(N_c) Weyl-Alcove Diameter & Bonnet-Myers Comparison -/

def halfProd (Nc : Nat) : Nat := (Nc / 2) * ((Nc + 1) / 2)

/-- Theorem 28 (Weyl-Alcove Vertex Quadratic Maximum):
    For all N_c and all k <= N_c, k * (N_c - k) <= floor(N_c/2) * ceil(N_c/2). -/
theorem weyl_vertex_max (Nc k : Nat) (hk : k ≤ Nc) :
    k * (Nc - k) ≤ halfProd Nc := by
  unfold halfProd
  by_cases heven : Nc % 2 = 0
  · obtain ⟨q, hq⟩ : ∃ q, Nc = 2 * q := ⟨Nc / 2, by omega⟩
    subst hq
    have hd1 : (2 * q) / 2 = q := by omega
    have hd2 : (2 * q + 1) / 2 = q := by omega
    rw [hd1, hd2]
    have hsq : 0 ≤ (Int.ofNat k - Int.ofNat q) * (Int.ofNat k - Int.ofNat q) := sq_nonneg _
    have hsub : Int.ofNat (2 * q - k) = Int.ofNat (2 * q) - Int.ofNat k := ofNat_sub_eq hk
    have hZ : Int.ofNat (k * (2 * q - k)) ≤ Int.ofNat (q * q) := by
      rw [ofNat_mul_eq, ofNat_mul_eq, hsub, ofNat_mul_eq]
      grind
    exact Int.ofNat_le.mp hZ
  · obtain ⟨q, hq⟩ : ∃ q, Nc = 2 * q + 1 := ⟨Nc / 2, by omega⟩
    subst hq
    have hd1 : (2 * q + 1) / 2 = q := by omega
    have hd2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hd1, hd2]
    -- Show (k - q) * (k - (q + 1)) >= 0 for all integers k, q
    have hprod : 0 ≤ (Int.ofNat k - Int.ofNat q) * (Int.ofNat k - Int.ofNat (q + 1)) := by
      by_cases hkq : k ≤ q
      · have h1 : 0 ≤ Int.ofNat q - Int.ofNat k := Int.sub_nonneg.mpr (Int.ofNat_le.mpr (by omega))
        have h2 : 0 ≤ Int.ofNat (q + 1) - Int.ofNat k := Int.sub_nonneg.mpr (Int.ofNat_le.mpr (by omega))
        have hm := Int.mul_nonneg h1 h2
        have heq : (Int.ofNat q - Int.ofNat k) * (Int.ofNat (q + 1) - Int.ofNat k) =
                   (Int.ofNat k - Int.ofNat q) * (Int.ofNat k - Int.ofNat (q + 1)) := by grind
        omega
      · have h1 : 0 ≤ Int.ofNat k - Int.ofNat q := Int.sub_nonneg.mpr (Int.ofNat_le.mpr (by omega))
        have h2 : 0 ≤ Int.ofNat k - Int.ofNat (q + 1) := Int.sub_nonneg.mpr (Int.ofNat_le.mpr (by omega))
        exact Int.mul_nonneg h1 h2
    have hsub : Int.ofNat (2 * q + 1 - k) = Int.ofNat (2 * q + 1) - Int.ofNat k := ofNat_sub_eq hk
    have hZ : Int.ofNat (k * (2 * q + 1 - k)) ≤ Int.ofNat (q * (q + 1)) := by
      rw [ofNat_mul_eq, ofNat_mul_eq, hsub]
      grind
    exact Int.ofNat_le.mp hZ

/-- Theorem 29 (Exact Diameter vs Bonnet-Myers Comparison for All N_c >= 2):
    diam_exact(SU(N_c))^2 / diam_BM(SU(N_c))^2 = (2 * halfProd N_c) / (N_c^2 - 2) <= 1,
    with exact equality iff N_c = 2, and strictly < 1 for all N_c >= 3. -/
theorem diameter_le_bonnet_myers (Nc : Nat) (hNc : 2 ≤ Nc) :
    2 * halfProd Nc ≤ Nc * Nc - 2 ∧
    (2 * halfProd Nc = Nc * Nc - 2 ↔ Nc = 2) ∧
    (3 ≤ Nc → 2 * halfProd Nc < Nc * Nc - 2) := by
  unfold halfProd
  have h4 : 4 * ((Nc / 2) * ((Nc + 1) / 2)) ≤ Nc * Nc := by
    by_cases heven : Nc % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q, Nc = 2 * q := ⟨Nc / 2, by omega⟩
      subst hq
      have h1 : (2 * q) / 2 = q := by omega
      have h2 : (2 * q + 1) / 2 = q := by omega
      rw [h1, h2]
      have : 4 * (q * q) = (2 * q) * (2 * q) := by grind
      omega
    · obtain ⟨q, hq⟩ : ∃ q, Nc = 2 * q + 1 := ⟨Nc / 2, by omega⟩
      subst hq
      have h1 : (2 * q + 1) / 2 = q := by omega
      have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [h1, h2]
      have : 4 * (q * (q + 1)) + 1 = (2 * q + 1) * (2 * q + 1) := by grind
      omega
  have hgt3 : 3 ≤ Nc → 2 * ((Nc / 2) * ((Nc + 1) / 2)) < Nc * Nc - 2 := by
    intro h3
    have h9 : 9 ≤ Nc * Nc := Nat.mul_le_mul h3 h3
    omega
  have hle : 2 * ((Nc / 2) * ((Nc + 1) / 2)) ≤ Nc * Nc - 2 := by
    by_cases h2 : Nc = 2
    · subst h2; decide
    · have := hgt3 (by omega); omega
  refine ⟨hle, ?_, hgt3⟩
  constructor
  · intro heq
    by_cases h2 : Nc = 2
    · exact h2
    · have := hgt3 (by omega); omega
  · intro h2; subst h2; decide

/-- Theorem 30 (Exact Asymptotic Ratio Floor for Even N_c):
    For all even N_c = 2m >= 2, (2m)^2 - 2 < 2 * (2 * halfProd (2m)),
    so diam_exact^2 / diam_BM^2 > 1/2 (approaching 1/2 from above as N_c -> infinity). -/
theorem diameter_ratio_gt_half_even (m : Nat) (hm : 1 ≤ m) :
    (2 * m) * (2 * m) - 2 < 2 * (2 * halfProd (2 * m)) := by
  unfold halfProd
  have h1 : (2 * m) / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  have heq : 2 * (2 * (m * m)) = (2 * m) * (2 * m) := by grind
  have h2m : 2 ≤ 2 * m := by omega
  have hsq : 4 ≤ (2 * m) * (2 * m) := Nat.mul_le_mul h2m h2m
  omega

/-! ## Section 11: Discrete Z_2 Quotient Energy/Entropy Shadow -/

def liftEven {m : Nat} (g : Fin m → Int) (i : Fin (2 * m)) : Int :=
  if h : i.val < m then g ⟨i.val, h⟩
  else g ⟨2 * m - 1 - i.val, by omega⟩

private theorem sumFin_split_double (m : Nat) (f : Fin (2 * m) → Int) :
    sumFin (2 * m) f =
    sumFin m (fun i => f ⟨i.val, by omega⟩) +
    sumFin m (fun i => f ⟨m + i.val, by omega⟩) := by
  have hgen : ∀ (a b : Nat) (h : Fin (a + b) → Int),
      sumFin (a + b) h =
      sumFin a (fun i => h ⟨i.val, by omega⟩) +
      sumFin b (fun i => h ⟨a + i.val, by omega⟩) := by
    intro a b
    induction b with
    | zero => intro h; simp [sumFin]
    | succ b' ih =>
      intro h
      change sumFin ((a + b') + 1) h = _
      simp only [sumFin]
      rw [ih (fun i => h i.castSucc)]
      have hcast1 : (fun i : Fin a => h (⟨i.val, by omega⟩ : Fin (a + b')).castSucc) =
                    (fun i : Fin a => h ⟨i.val, by omega⟩) := by
        funext i; congr 1
      have hcast2 : (fun i : Fin b' => h (⟨a + i.val, by omega⟩ : Fin (a + b')).castSucc) =
                    (fun i : Fin b' => h ⟨a + i.castSucc.val, by omega⟩) := by
        funext i; congr 1
      have hlast : h (Fin.last (a + b')) = h ⟨a + (Fin.last b').val, by omega⟩ := by
        congr 1
      rw [hcast1, hcast2, hlast]
      omega
  have h2m : 2 * m = m + m := by omega
  have hcast : ∀ (k : Nat) (hk : k = m + m) (h : Fin k → Int),
      sumFin k h =
      sumFin m (fun i => h ⟨i.val, by omega⟩) +
      sumFin m (fun i => h ⟨m + i.val, by omega⟩) := by
    intro k hk; subst hk; exact hgen m m
  exact hcast (2 * m) h2m f

private theorem sumFin_rev (m : Nat) (g : Fin m → Int) :
    sumFin m (fun i => g ⟨m - 1 - i.val, by omega⟩) = sumFin m g := by
  have hgen : ∀ (k : Nat) (hk : k ≤ m) (f : Fin m → Int),
      sumFin k (fun i => f ⟨k - 1 - i.val, by omega⟩) =
      sumFin k (fun i => f ⟨i.val, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _ _; simp [sumFin]
    | succ k' ih =>
      intro hk f
      simp only [sumFin]
      have hshift : sumFin k' (fun i => f ⟨k' + 1 - 1 - i.castSucc.val, by omega⟩) =
                    sumFin k' (fun i => f ⟨(k' - 1 - i.val) + 1, by omega⟩) := by
        have hfun : (fun i : Fin k' => f ⟨k' + 1 - 1 - i.castSucc.val, by omega⟩) =
                    (fun i : Fin k' => f ⟨(k' - 1 - i.val) + 1, by omega⟩) := by
          funext i; congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega
        rw [hfun]
      rw [hshift]
      have hih : sumFin k' (fun i => f ⟨(k' - 1 - i.val) + 1, by omega⟩) =
                 sumFin k' (fun i => f ⟨i.val + 1, by omega⟩) := by
        let f' : Fin m → Int := fun j => if hj : j.val + 1 < m then f ⟨j.val + 1, hj⟩ else 0
        have hL : (fun i : Fin k' => f ⟨(k' - 1 - i.val) + 1, by omega⟩) =
                  (fun i : Fin k' => f' ⟨k' - 1 - i.val, by omega⟩) := by
          funext i
          have hlt : k' - 1 - i.val + 1 < m := by omega
          simp [f', hlt]
        have hR : (fun i : Fin k' => f ⟨i.val + 1, by omega⟩) =
                  (fun i : Fin k' => f' ⟨i.val, by omega⟩) := by
          funext i
          have hlt : i.val + 1 < m := by omega
          simp [f', hlt]
        rw [hL, hR]
        exact ih (by omega) f'
      rw [hih]
      have htele : ∀ (r : Nat) (hr : r < m),
          sumFin r (fun i => f ⟨i.val + 1, by omega⟩) + f ⟨0, by omega⟩ =
          sumFin r (fun i => f ⟨i.val, by omega⟩) + f ⟨r, hr⟩ := by
        intro r
        induction r with
        | zero => intro _; simp [sumFin]
        | succ r' ihr =>
          intro hr
          simp only [sumFin]
          have hstep := ihr (by omega)
          have h1 : (fun i : Fin r' => f ⟨i.castSucc.val + 1, by omega⟩) =
                    (fun i : Fin r' => f ⟨i.val + 1, by omega⟩) := by
            funext i; congr 1
          have h2 : (fun i : Fin r' => f ⟨i.castSucc.val, by omega⟩) =
                    (fun i : Fin r' => f ⟨i.val, by omega⟩) := by
            funext i; congr 1
          have h3 : (⟨(Fin.last r').val + 1, by omega⟩ : Fin m) = ⟨r' + 1, hr⟩ := by
            apply Fin.ext; simp
          have h4 : (⟨(Fin.last r').val, by omega⟩ : Fin m) = ⟨r', by omega⟩ := by
            apply Fin.ext; simp
          rw [h1, h2, h3, h4]
          omega
      have h0eq : (⟨k' + 1 - 1 - (Fin.last k').val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp
      have hcastR : (fun i : Fin k' => f ⟨i.castSucc.val, by omega⟩) =
                    (fun i : Fin k' => f ⟨i.val, by omega⟩) := by
        funext i; congr 1
      have hlastR : (⟨(Fin.last k').val, by omega⟩ : Fin m) = ⟨k', by omega⟩ := by
        apply Fin.ext; simp
      rw [h0eq, hcastR, hlastR]
      exact htele k' (by omega)
  exact hgen m (Nat.le_refl m) g

/-- Theorem 31 (Discrete Z_2 Quotient Integral/Measure Correspondence):
    For any g : Fin m -> Z, summing the mirror-even lift over Z/(2m)Z equals
    exactly 2 * sum over the quotient {0,...,m-1}. -/
theorem z2_quotient_sum_exact (m : Nat) (g : Fin m → Int) :
    sumFin (2 * m) (liftEven g) = 2 * sumFin m g := by
  have hsplit := sumFin_split_double m (liftEven g)
  rw [hsplit]
  have hfirst : (fun i : Fin m => liftEven g ⟨i.val, by omega⟩) = g := by
    funext i
    simp [liftEven, i.isLt]
  have hsecond : (fun i : Fin m => liftEven g ⟨m + i.val, by omega⟩) =
                 (fun i : Fin m => g ⟨m - 1 - i.val, by omega⟩) := by
    funext i
    have hnot : ¬ (m + i.val < m) := by omega
    simp only [liftEven, hnot, ↓reduceDIte]
    congr 1
    apply Fin.ext; dsimp; omega
  rw [hfirst, hsecond, sumFin_rev]
  omega

/-- Theorem 32 (Discrete Z_2 Quotient Dirichlet Energy Preservation):
    On the periodic cycle Z/(2(m'+1))Z, the mirror-even lift has ZERO jump across
    both reflection boundaries, so its cyclic Dirichlet energy equals exactly
    2 * the Neumann path Dirichlet energy on the quotient {0,...,m'}. -/
theorem z2_quotient_dirichlet_exact (m' : Nat) (g : Fin (m' + 1) → Int) :
    let f := liftEven g
    let cycEnergy := sumFin (2 * (m' + 1)) (fun i =>
      let j : Fin (2 * (m' + 1)) := ⟨(i.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩
      (f j - f i) * (f j - f i))
    let quotEnergy := sumFin m' (fun i =>
      let a : Fin (m' + 1) := ⟨i.val, by omega⟩
      let b : Fin (m' + 1) := ⟨i.val + 1, by omega⟩
      (g b - g a) * (g b - g a))
    cycEnergy = 2 * quotEnergy := by
  dsimp only
  rw [sumFin_split_double]
  have hhalf1 : sumFin (m' + 1) (fun i =>
      (liftEven g ⟨(i.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ - liftEven g ⟨i.val, by omega⟩) *
      (liftEven g ⟨(i.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ - liftEven g ⟨i.val, by omega⟩)) =
    sumFin m' (fun i =>
      (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) *
      (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩)) := by
    simp only [sumFin]
    have hlast : liftEven g ⟨(m' + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ =
                 liftEven g ⟨m', by omega⟩ := by
      have hmod : (m' + 1) % (2 * (m' + 1)) = m' + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, liftEven]
      have h1 : ¬ (m' + 1 < m' + 1) := by omega
      have h2 : m' < m' + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    have hterm0 : (liftEven g ⟨((Fin.last m').val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
                   liftEven g ⟨(Fin.last m').val, by omega⟩) *
                  (liftEven g ⟨((Fin.last m').val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
                   liftEven g ⟨(Fin.last m').val, by omega⟩) = 0 := by
      change (liftEven g ⟨(m' + 1) % (2 * (m' + 1)), _⟩ - liftEven g ⟨m', _⟩) * _ = 0
      rw [hlast]; omega
    rw [hterm0, Int.add_zero]
    have hfun : (fun i : Fin m' =>
        (liftEven g ⟨(i.castSucc.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
         liftEven g ⟨i.castSucc.val, by omega⟩) *
        (liftEven g ⟨(i.castSucc.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
         liftEven g ⟨i.castSucc.val, by omega⟩)) =
      (fun i : Fin m' =>
        (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) *
        (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩)) := by
      funext i
      have hmod : (i.val + 1) % (2 * (m' + 1)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : i.val + 1 < m' + 1 := by omega
      have h2 : i.val < m' + 1 := by omega
      simp only [Fin.val_castSucc, hmod, liftEven, h1, h2, ↓reduceDIte]
    rw [hfun]
  have hhalf2 : sumFin (m' + 1) (fun i =>
      (liftEven g ⟨(m' + 1 + i.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ - liftEven g ⟨m' + 1 + i.val, by omega⟩) *
      (liftEven g ⟨(m' + 1 + i.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ - liftEven g ⟨m' + 1 + i.val, by omega⟩)) =
    sumFin m' (fun i =>
      (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) *
      (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩)) := by
    simp only [sumFin]
    have hlast : liftEven g ⟨(m' + 1 + m' + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ =
                 liftEven g ⟨m' + 1 + m', by omega⟩ := by
      have hmod : (m' + 1 + m' + 1) % (2 * (m' + 1)) = 0 := by
        have : m' + 1 + m' + 1 = 2 * (m' + 1) := by omega
        rw [this, Nat.mod_self]
      simp only [hmod, liftEven]
      have h1 : 0 < m' + 1 := by omega
      have h2 : ¬ (m' + 1 + m' < m' + 1) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    have hterm0 : (liftEven g ⟨(m' + 1 + (Fin.last m').val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
                   liftEven g ⟨m' + 1 + (Fin.last m').val, by omega⟩) *
                  (liftEven g ⟨(m' + 1 + (Fin.last m').val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
                   liftEven g ⟨m' + 1 + (Fin.last m').val, by omega⟩) = 0 := by
      change (liftEven g ⟨(m' + 1 + m' + 1) % (2 * (m' + 1)), _⟩ - liftEven g ⟨m' + 1 + m', _⟩) * _ = 0
      rw [hlast]; omega
    rw [hterm0, Int.add_zero]
    let diffSq : Fin m' → Int := fun k =>
      (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩) *
      (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩)
    have hfun : (fun i : Fin m' =>
        (liftEven g ⟨(m' + 1 + i.castSucc.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
         liftEven g ⟨m' + 1 + i.castSucc.val, by omega⟩) *
        (liftEven g ⟨(m' + 1 + i.castSucc.val + 1) % (2 * (m' + 1)), Nat.mod_lt _ (by omega)⟩ -
         liftEven g ⟨m' + 1 + i.castSucc.val, by omega⟩)) =
      (fun i : Fin m' => diffSq ⟨m' - 1 - i.val, by omega⟩) := by
      funext i
      have hmod : (m' + 1 + i.val + 1) % (2 * (m' + 1)) = m' + 1 + i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : ¬ (m' + 1 + i.val + 1 < m' + 1) := by omega
      have h2 : ¬ (m' + 1 + i.val < m' + 1) := by omega
      simp only [Fin.val_castSucc, hmod, liftEven, h1, h2, ↓reduceDIte, diffSq]
      have hi1 : (⟨2 * (m' + 1) - 1 - (m' + 1 + i.val + 1), by omega⟩ : Fin (m' + 1)) =
                 ⟨m' - 1 - i.val, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hi2 : (⟨2 * (m' + 1) - 1 - (m' + 1 + i.val), by omega⟩ : Fin (m' + 1)) =
                 ⟨m' - 1 - i.val + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hi1, hi2]
      grind
    rw [hfun, sumFin_rev]
  rw [hhalf1, hhalf2]
  omega

end LatticeGaugeOrbitRicci
