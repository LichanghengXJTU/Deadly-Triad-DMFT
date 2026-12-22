/-
=============================================================================
V0032DMFT/Foundations.lean
Complete Lean 4 Formalization of High-Dimensional DMFT Shared Foundations
(Ported 1-to-1 from Step01_03, Step04_06, Step07_08, Step09_10, Step11 in Coq,
 with 0 sorry and 0 custom axioms.)
=============================================================================
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace DMFTFoundations

/-! ## Section 0. Finite-Sum, Vector Inner-Product, and Bilinear Kernel Algebra -/

def sumN : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, f => sumN k f + f k

@[simp] theorem sumN_zero_len (f : ℕ → ℝ) : sumN 0 f = 0 := rfl
@[simp] theorem sumN_succ (k : ℕ) (f : ℕ → ℝ) : sumN (k + 1) f = sumN k f + f k := rfl

theorem sumN_eq_finset_sum (n : ℕ) (f : ℕ → ℝ) :
    sumN n f = Finset.sum (Finset.range n) f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, Finset.sum_range_succ, ih]

theorem sumN_ext (n : ℕ) (f g : ℕ → ℝ) (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_zero (n : ℕ) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, ih]

theorem sumN_const (n : ℕ) (c : ℝ) : sumN n (fun _ => c) = (n : ℝ) * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_plus (n : ℕ) (f g : ℕ → ℝ) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_minus (n : ℕ) (f g : ℕ → ℝ) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_opp (n : ℕ) (f : ℕ → ℝ) :
    sumN n (fun i => -f i) = -sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_scale_l (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_scale_r (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih]; ring

theorem sumN_comm (n1 n2 : ℕ) (h : ℕ → ℕ → ℝ) :
    sumN n1 (fun i => sumN n2 (fun j => h i j)) =
    sumN n2 (fun j => sumN n1 (fun i => h i j)) := by
  induction n1 with
  | zero => symm; exact sumN_zero n2
  | succ m ihm => simp only [sumN, ihm, ← sumN_plus]

theorem sumN_mul_prod (n1 n2 : ℕ) (f g : ℕ → ℝ) :
    sumN n1 f * sumN n2 g = sumN n1 (fun i => sumN n2 (fun j => f i * g j)) := by
  rw [← sumN_scale_r]
  apply sumN_ext
  intro i _
  rw [← sumN_scale_l]

theorem sumN_nonneg (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    have h1 : 0 ≤ sumN k f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    linarith

theorem sumN_eq_zero_nonneg (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i < n → 0 ≤ f i) (hsum : sumN n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [sumN] at hsum
    have hk1 : 0 ≤ sumN k f := sumN_nonneg k f (fun r hr => hf r (Nat.lt_succ_of_lt hr))
    have hk2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    by_cases hik : i = k
    · subst hik; linarith
    · have hik_lt : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
      exact ih (fun r hr => hf r (Nat.lt_succ_of_lt hr)) (by linarith) i hik_lt

abbrev Vec := ℕ → ℝ
abbrev Mat := ℕ → ℕ → ℝ

def dot (N : ℕ) (u v : Vec) : ℝ := sumN N (fun j => u j * v j)

theorem dot_comm (N : ℕ) (u v : Vec) : dot N u v = dot N v u := by
  unfold dot; apply sumN_ext; intro _ _; ring

theorem dot_zero_l (N : ℕ) (v : Vec) : dot N (fun _ => 0) v = 0 := by
  unfold dot
  calc sumN N (fun j => 0 * v j) = sumN N (fun _ => 0) := by apply sumN_ext; intro _ _; ring
    _ = 0 := sumN_zero N

theorem dot_zero_r (N : ℕ) (u : Vec) : dot N u (fun _ => 0) = 0 := by
  rw [dot_comm]; exact dot_zero_l N u

theorem dot_add_l (N : ℕ) (u1 u2 v : Vec) :
    dot N (fun j => u1 j + u2 j) v = dot N u1 v + dot N u2 v := by
  unfold dot; rw [← sumN_plus]; apply sumN_ext; intro _ _; ring

theorem dot_sub_l (N : ℕ) (u1 u2 v : Vec) :
    dot N (fun j => u1 j - u2 j) v = dot N u1 v - dot N u2 v := by
  unfold dot; rw [← sumN_minus]; apply sumN_ext; intro _ _; ring

theorem dot_scale_l (N : ℕ) (c : ℝ) (u v : Vec) :
    dot N (fun j => c * u j) v = c * dot N u v := by
  unfold dot; rw [← sumN_scale_l]; apply sumN_ext; intro _ _; ring

theorem dot_add_r (N : ℕ) (u v1 v2 : Vec) :
    dot N u (fun j => v1 j + v2 j) = dot N u v1 + dot N u v2 := by
  rw [dot_comm N u, dot_add_l, dot_comm N v1, dot_comm N v2]

theorem dot_scale_r (N : ℕ) (c : ℝ) (u v : Vec) :
    dot N u (fun j => c * v j) = c * dot N u v := by
  rw [dot_comm N u, dot_scale_l, dot_comm N v]

/-! ## Section 1. Stage 1–3: 3-Sector Microscopic Equations, FGF Z[J], Dirac & Fourier Split -/

inductive Sector where
  | SecW | SecPi | SecMu
  deriving DecidableEq, Repr

structure V0001Hyper where
  gamma_h  : ℝ
  eta_w_h  : ℝ
  eta_pi_h : ℝ
  eta_mu_h : ℝ
  sig_pi_h : ℝ
  sig_mu_h : ℝ
  b_mu_h   : ℝ

def V0001_canonical (eta_w eta_pi : ℝ) : V0001Hyper :=
  { gamma_h  := 199 / 200
    eta_w_h  := eta_w
    eta_pi_h := eta_pi
    eta_mu_h := 0
    sig_pi_h := 4 / 5
    sig_mu_h := 1
    b_mu_h   := 3 / 10 }

@[ext]
structure Param3 where
  p_w  : Vec
  p_pi : Vec
  p_mu : Vec

structure TransitionSample where
  s_cur  : ℕ
  s_next : ℕ
  xi_act : ℝ
  r_ext  : ℝ

def gauss_pdf (m sig x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * sig)⁻¹ * Real.exp (-((x - m) ^ 2) / (2 * sig ^ 2))

def proj_V (N : ℕ) (phi : ℕ → Vec) (w : Vec) (s : ℕ) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ * dot N w (phi s)

def proj_pi (M : ℕ) (psi : ℕ → Vec) (th_pi : Vec) (s : ℕ) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * dot M th_pi (psi s)

def proj_mu (M : ℕ) (b_mu : ℝ) (psi : ℕ → Vec) (th_mu : Vec) (s : ℕ) : ℝ :=
  b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M th_mu (psi s)

theorem eq01_v0001_policy_gap_residual (m_pi m_mu sig_mu xi : ℝ) :
    let a := m_mu + sig_mu * xi
    let tau := m_mu - m_pi
    a - m_pi = tau + sig_mu * xi := by
  dsimp; ring

def rho_from_densities (m_pi m_mu sig_pi sig_mu a : ℝ) : ℝ :=
  gauss_pdf m_pi sig_pi a / gauss_pdf m_mu sig_mu a

def rho_compact_R (sig_pi sig_mu tau xi : ℝ) : ℝ :=
  (sig_mu / sig_pi) * Real.exp (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)

def rho_expanded_tau_xi (sig_pi sig_mu tau xi : ℝ) : ℝ :=
  (sig_mu / sig_pi) *
    Real.exp (-(tau ^ 2) / (2 * sig_pi ^ 2)
              - (sig_mu * tau * xi) / (sig_pi ^ 2)
              + (1 / 2) * (1 - sig_mu ^ 2 / sig_pi ^ 2) * xi ^ 2)

theorem eq02_v0001_gaussian_importance_ratio (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu) :
    let a := m_mu + sig_mu * xi
    let tau := m_mu - m_pi
    rho_from_densities m_pi m_mu sig_pi sig_mu a = rho_compact_R sig_pi sig_mu tau xi ∧
    rho_compact_R sig_pi sig_mu tau xi = rho_expanded_tau_xi sig_pi sig_mu tau xi := by
  dsimp only
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt h2pi_pos
  have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
  have hsmu_ne : sig_mu ≠ 0 := ne_of_gt hsmu
  constructor
  · unfold rho_from_densities gauss_pdf rho_compact_R
    have hexp_ne : Real.exp (-((m_mu + sig_mu * xi - m_mu) ^ 2) / (2 * sig_mu ^ 2)) ≠ 0 :=
      ne_of_gt (Real.exp_pos _)
    have hpre :
        ((Real.sqrt (2 * Real.pi) * sig_pi)⁻¹ *
          Real.exp (-((m_mu + sig_mu * xi - m_pi) ^ 2) / (2 * sig_pi ^ 2))) /
        ((Real.sqrt (2 * Real.pi) * sig_mu)⁻¹ *
          Real.exp (-((m_mu + sig_mu * xi - m_mu) ^ 2) / (2 * sig_mu ^ 2))) =
        (sig_mu / sig_pi) *
          (Real.exp (-((m_mu + sig_mu * xi - m_pi) ^ 2) / (2 * sig_pi ^ 2)) /
           Real.exp (-((m_mu + sig_mu * xi - m_mu) ^ 2) / (2 * sig_mu ^ 2))) := by
      field_simp; ring
    rw [hpre, ← Real.exp_sub]
    congr 1; congr 1
    field_simp
    ring
  · unfold rho_compact_R rho_expanded_tau_xi
    congr 1; congr 1
    field_simp
    ring

theorem eq03_v0001_td_residual_decomp (N : ℕ) (gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
    let r_s := proj_V N phi w_R s
    r_s + gamma * proj_V N phi w s_next - proj_V N phi w s =
    (Real.sqrt (N : ℝ))⁻¹ *
      (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
  dsimp only [proj_V]
  rw [dot_sub_l]
  ring

def force_w (rho Delta : ℝ) : ℝ := rho * Delta
def force_pi (sig_pi rho Delta R_act : ℝ) : ℝ := rho * Delta * R_act / (sig_pi ^ 2)
def force_mu_v0001 : ℝ := 0

structure ComplexVal where
  re_part : ℝ
  im_part : ℝ
  deriving DecidableEq

def exp_i (phase : ℝ) : ComplexVal := ⟨Real.cos phase, Real.sin phase⟩

def path_source_phase (L N M : ℕ) (J : ℕ → Param3) (X_path : ℕ → Param3) : ℝ :=
  sumN (L + 1) (fun n =>
    dot N (J n).p_w (X_path n).p_w +
    dot M (J n).p_pi (X_path n).p_pi +
    dot M (J n).p_mu (X_path n).p_mu)

structure NormExpectation (Omega : Type*) where
  E_val   : (Omega → ℝ) → ℝ
  E_ext   : ∀ f g, (∀ w, f w = g w) → E_val f = E_val g
  E_const : ∀ c, E_val (fun _ => c) = c
  E_lin   : ∀ a b f g, E_val (fun w => a * f w + b * g w) = a * E_val f + b * E_val g

theorem E_add {Omega : Type*} (E : NormExpectation Omega) (f g : Omega → ℝ) :
    E.E_val (fun w => f w + g w) = E.E_val f + E.E_val g := by
  have hfg : (fun w => f w + g w) = (fun w => 1 * f w + 1 * g w) := by ext w; ring
  rw [hfg, E.E_lin]; ring

theorem E_scale {Omega : Type*} (E : NormExpectation Omega) (c : ℝ) (f : Omega → ℝ) :
    E.E_val (fun w => c * f w) = c * E.E_val f := by
  have hcf : (fun w => c * f w) = (fun w => c * f w + 0 * (0 : ℝ)) := by ext w; ring
  rw [hcf, E.E_lin, E.E_const]; ring

def FGF_Z {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3) (J : ℕ → Param3) : ComplexVal :=
  ⟨E.E_val (fun w => Real.cos (path_source_phase L N M J (X_traj w))),
   E.E_val (fun w => Real.sin (path_source_phase L N M J (X_traj w)))⟩

def zero_sources : ℕ → Param3 :=
  fun _ => { p_w := fun _ => 0, p_pi := fun _ => 0, p_mu := fun _ => 0 }

theorem eq05_fgf_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  have hphase0 : ∀ w, path_source_phase L N M zero_sources (X_traj w) = 0 := by
    intro w
    unfold path_source_phase zero_sources
    calc sumN (L + 1) (fun n =>
            dot N (fun _ => 0) (X_traj w n).p_w +
            dot M (fun _ => 0) (X_traj w n).p_pi +
            dot M (fun _ => 0) (X_traj w n).p_mu)
      _ = sumN (L + 1) (fun _ => 0) := by
            apply sumN_ext; intro n _; rw [dot_zero_l, dot_zero_l, dot_zero_l]; ring
      _ = 0 := sumN_zero (L + 1)
  unfold FGF_Z
  congr 1
  · calc E.E_val (fun w => Real.cos (path_source_phase L N M zero_sources (X_traj w)))
      _ = E.E_val (fun _ => 1) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.cos_zero])
      _ = 1 := E.E_const 1
  · calc E.E_val (fun w => Real.sin (path_source_phase L N M zero_sources (X_traj w)))
      _ = E.E_val (fun _ => 0) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.sin_zero])
      _ = 0 := E.E_const 0

def dirac_eval {Y : Type*} (target : Y) (G : Y → ℝ) : ℝ := G target

theorem eq06_dirac_embedding_elimination {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) := rfl

structure AuxFieldsB where
  Del_b    : ℕ → ℝ
  tau_b    : ℕ → ℝ
  Delhat_b : ℕ → ℝ
  tauhat_b : ℕ → ℝ
  Fw_b     : ℕ → ℝ
  Fpi_b    : ℕ → ℝ
  Fmu_b    : ℕ → ℝ

def S_fourier_step_LHS (N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec) (Xn Xnext Xhat J_n : Param3)
    (aux : AuxFieldsB) (s_of s_next_of : ℕ → ℕ) : ℝ :=
  (dot N J_n.p_w Xn.p_w + dot M J_n.p_pi Xn.p_pi + dot M J_n.p_mu Xn.p_mu)
  + dot N Xhat.p_w (fun j => Xnext.p_w j - Xn.p_w j - cw * sumN B (fun b => aux.Fw_b b * phi (s_of b) j))
  + dot M Xhat.p_pi (fun j => Xnext.p_pi j - Xn.p_pi j - cpi * sumN B (fun b => aux.Fpi_b b * psi (s_of b) j))
  + dot M Xhat.p_mu (fun j => Xnext.p_mu j - Xn.p_mu j - cmu * sumN B (fun b => aux.Fmu_b b * psi (s_of b) j))
  + sumN B (fun b =>
      aux.Delhat_b b *
        (aux.Del_b b - ((Real.sqrt (N : ℝ))⁻¹ * dot N (fun j => w_R j - Xn.p_w j) (phi (s_of b))
                        + gamma * ((Real.sqrt (N : ℝ))⁻¹ * dot N Xn.p_w (phi (s_next_of b)))))
      + aux.tauhat_b b *
        (aux.tau_b b - (b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M Xn.p_mu (psi (s_of b))
                        - (Real.sqrt (M : ℝ))⁻¹ * dot M Xn.p_pi (psi (s_of b)))))

def S_kin_src_aux_step (N M B : ℕ) (b_mu : ℝ)
    (Xn Xnext Xhat J_n : Param3) (aux : AuxFieldsB) : ℝ :=
  (dot N J_n.p_w Xn.p_w + dot M J_n.p_pi Xn.p_pi + dot M J_n.p_mu Xn.p_mu)
  + dot N Xhat.p_w (fun j => Xnext.p_w j - Xn.p_w j)
  + dot M Xhat.p_pi (fun j => Xnext.p_pi j - Xn.p_pi j)
  + dot M Xhat.p_mu (fun j => Xnext.p_mu j - Xn.p_mu j)
  + sumN B (fun b => aux.Delhat_b b * aux.Del_b b + aux.tauhat_b b * (aux.tau_b b - b_mu))

def curr_phi (N : ℕ) (cw : ℝ) (w_R : Vec) (Xn Xhat : Param3) (aux : AuxFieldsB) (b : ℕ) : Vec :=
  fun j =>
    -cw * aux.Fw_b b * Xhat.p_w j
    - (Real.sqrt (N : ℝ))⁻¹ * aux.Delhat_b b * (w_R j - Xn.p_w j)

def curr_phi_next (N : ℕ) (gamma : ℝ) (Xn : Param3) (aux : AuxFieldsB) (b : ℕ) : Vec :=
  fun j => -(gamma * (Real.sqrt (N : ℝ))⁻¹) * aux.Delhat_b b * Xn.p_w j

def curr_psi (M : ℕ) (cpi cmu : ℝ) (Xn Xhat : Param3) (aux : AuxFieldsB) (b : ℕ) : Vec :=
  fun j =>
    -cpi * aux.Fpi_b b * Xhat.p_pi j
    - cmu * aux.Fmu_b b * Xhat.p_mu j
    - (Real.sqrt (M : ℝ))⁻¹ * aux.tauhat_b b * (Xn.p_mu j - Xn.p_pi j)

def S_feature_linear_step (N M B : ℕ) (gamma cw cpi cmu : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec) (Xn Xhat : Param3) (aux : AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ) : ℝ :=
  sumN B (fun b =>
    dot N (curr_phi N cw w_R Xn Xhat aux b) (phi (s_of b)) +
    dot N (curr_phi_next N gamma Xn aux b) (phi (s_next_of b)) +
    dot M (curr_psi M cpi cmu Xn Xhat aux b) (psi (s_of b)))

theorem dot_sumN_swap (D B : ℕ) (c : ℝ) (u : Vec) (coef : ℕ → ℝ) (feat : ℕ → Vec) :
    dot D u (fun j => c * sumN B (fun b => coef b * feat b j)) =
    sumN B (fun b => dot D (fun j => c * coef b * u j) (feat b)) := by
  unfold dot
  calc sumN D (fun j => u j * (c * sumN B (fun b => coef b * feat b j)))
    _ = sumN D (fun j => sumN B (fun b => (c * coef b * u j) * feat b j)) := by
          apply sumN_ext; intro j _
          rw [← sumN_scale_l, ← sumN_scale_l]
          apply sumN_ext; intro b _; ring
    _ = sumN B (fun b => sumN D (fun j => c * coef b * u j * feat b j)) := sumN_comm D B _

theorem eq07_fourier_exponent_kin_constr_upd_split
    (N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec) (Xn Xnext Xhat J_n : Param3)
    (aux : AuxFieldsB) (s_of s_next_of : ℕ → ℕ) :
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R Xn Xnext Xhat J_n aux s_of s_next_of =
    S_kin_src_aux_step N M B b_mu Xn Xnext Xhat J_n aux +
    S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R Xn Xhat aux s_of s_next_of := by
  unfold S_fourier_step_LHS S_kin_src_aux_step S_feature_linear_step
  have hw : (fun j => Xnext.p_w j - Xn.p_w j - cw * sumN B (fun b => aux.Fw_b b * phi (s_of b) j)) =
      (fun j => (Xnext.p_w j - Xn.p_w j) + (-cw) * sumN B (fun b => aux.Fw_b b * phi (s_of b) j)) := by
    ext j; ring
  have hpi : (fun j => Xnext.p_pi j - Xn.p_pi j - cpi * sumN B (fun b => aux.Fpi_b b * psi (s_of b) j)) =
      (fun j => (Xnext.p_pi j - Xn.p_pi j) + (-cpi) * sumN B (fun b => aux.Fpi_b b * psi (s_of b) j)) := by
    ext j; ring
  have hmu : (fun j => Xnext.p_mu j - Xn.p_mu j - cmu * sumN B (fun b => aux.Fmu_b b * psi (s_of b) j)) =
      (fun j => (Xnext.p_mu j - Xn.p_mu j) + (-cmu) * sumN B (fun b => aux.Fmu_b b * psi (s_of b) j)) := by
    ext j; ring
  rw [hw, hpi, hmu, dot_add_r, dot_add_r, dot_add_r]
  rw [dot_sumN_swap N B (-cw) Xhat.p_w aux.Fw_b (fun b => phi (s_of b))]
  rw [dot_sumN_swap M B (-cpi) Xhat.p_pi aux.Fpi_b (fun b => psi (s_of b))]
  rw [dot_sumN_swap M B (-cmu) Xhat.p_mu aux.Fmu_b (fun b => psi (s_of b))]
  have hbatch :
      sumN B (fun b => dot N (fun j => -cw * aux.Fw_b b * Xhat.p_w j) (phi (s_of b)))
      + sumN B (fun b => dot M (fun j => -cpi * aux.Fpi_b b * Xhat.p_pi j) (psi (s_of b)))
      + sumN B (fun b => dot M (fun j => -cmu * aux.Fmu_b b * Xhat.p_mu j) (psi (s_of b)))
      + sumN B (fun b =>
          aux.Delhat_b b *
            (aux.Del_b b - ((Real.sqrt (N : ℝ))⁻¹ * dot N (fun j => w_R j - Xn.p_w j) (phi (s_of b))
                            + gamma * ((Real.sqrt (N : ℝ))⁻¹ * dot N Xn.p_w (phi (s_next_of b)))))
          + aux.tauhat_b b *
            (aux.tau_b b - (b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M Xn.p_mu (psi (s_of b))
                            - (Real.sqrt (M : ℝ))⁻¹ * dot M Xn.p_pi (psi (s_of b))))) =
      sumN B (fun b => aux.Delhat_b b * aux.Del_b b + aux.tauhat_b b * (aux.tau_b b - b_mu)) +
      sumN B (fun b =>
        dot N (curr_phi N cw w_R Xn Xhat aux b) (phi (s_of b)) +
        dot N (curr_phi_next N gamma Xn aux b) (phi (s_next_of b)) +
        dot M (curr_psi M cpi cmu Xn Xhat aux b) (psi (s_of b))) := by
    rw [← sumN_plus, ← sumN_plus, ← sumN_plus, ← sumN_plus]
    apply sumN_ext
    intro b _
    unfold curr_phi curr_phi_next curr_psi dot
    dsimp only
    have hcphi :
        sumN N (fun j => (-cw * aux.Fw_b b * Xhat.p_w j - (Real.sqrt (N : ℝ))⁻¹ * aux.Delhat_b b * (w_R j - Xn.p_w j)) * phi (s_of b) j) +
        sumN N (fun j => -(gamma * (Real.sqrt (N : ℝ))⁻¹) * aux.Delhat_b b * Xn.p_w j * phi (s_next_of b) j) =
        sumN N (fun j => -cw * aux.Fw_b b * Xhat.p_w j * phi (s_of b) j) -
        aux.Delhat_b b * ((Real.sqrt (N : ℝ))⁻¹ * sumN N (fun j => (w_R j - Xn.p_w j) * phi (s_of b) j) +
                          gamma * ((Real.sqrt (N : ℝ))⁻¹ * sumN N (fun j => Xn.p_w j * phi (s_next_of b) j))) := by
      have hl : sumN N (fun j => (-cw * aux.Fw_b b * Xhat.p_w j - (Real.sqrt (N : ℝ))⁻¹ * aux.Delhat_b b * (w_R j - Xn.p_w j)) * phi (s_of b) j) +
          sumN N (fun j => -(gamma * (Real.sqrt (N : ℝ))⁻¹) * aux.Delhat_b b * Xn.p_w j * phi (s_next_of b) j) =
          sumN N (fun j => -cw * aux.Fw_b b * Xhat.p_w j * phi (s_of b) j -
            aux.Delhat_b b * (Real.sqrt (N : ℝ))⁻¹ * ((w_R j - Xn.p_w j) * phi (s_of b) j) -
            aux.Delhat_b b * gamma * (Real.sqrt (N : ℝ))⁻¹ * (Xn.p_w j * phi (s_next_of b) j)) := by
        rw [← sumN_plus]; apply sumN_ext; intro j _; ring
      rw [hl, sumN_minus, sumN_minus, sumN_scale_l, sumN_scale_l]; ring
    have hcpsi :
        sumN M (fun j => (-cpi * aux.Fpi_b b * Xhat.p_pi j - cmu * aux.Fmu_b b * Xhat.p_mu j -
                          (Real.sqrt (M : ℝ))⁻¹ * aux.tauhat_b b * (Xn.p_mu j - Xn.p_pi j)) * psi (s_of b) j) =
        sumN M (fun j => -cpi * aux.Fpi_b b * Xhat.p_pi j * psi (s_of b) j) +
        sumN M (fun j => -cmu * aux.Fmu_b b * Xhat.p_mu j * psi (s_of b) j) -
        aux.tauhat_b b * ((Real.sqrt (M : ℝ))⁻¹ * sumN M (fun j => Xn.p_mu j * psi (s_of b) j) -
                          (Real.sqrt (M : ℝ))⁻¹ * sumN M (fun j => Xn.p_pi j * psi (s_of b) j)) := by
      have hl : sumN M (fun j => (-cpi * aux.Fpi_b b * Xhat.p_pi j - cmu * aux.Fmu_b b * Xhat.p_mu j -
                          (Real.sqrt (M : ℝ))⁻¹ * aux.tauhat_b b * (Xn.p_mu j - Xn.p_pi j)) * psi (s_of b) j) =
          sumN M (fun j => -cpi * aux.Fpi_b b * Xhat.p_pi j * psi (s_of b) j +
            (-cmu * aux.Fmu_b b * Xhat.p_mu j * psi (s_of b) j) -
            aux.tauhat_b b * (Real.sqrt (M : ℝ))⁻¹ * (Xn.p_mu j * psi (s_of b) j) +
            aux.tauhat_b b * (Real.sqrt (M : ℝ))⁻¹ * (Xn.p_pi j * psi (s_of b) j)) := by
        apply sumN_ext; intro j _; ring
      rw [hl, sumN_plus, sumN_minus, sumN_plus, sumN_scale_l, sumN_scale_l]; ring
    rw [hcphi, hcpsi]
    ring
  linarith

theorem eq07b_multi_iteration_fourier_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) := by
  rw [← sumN_plus]
  apply sumN_ext
  intro n _
  exact eq07_fourier_exponent_kin_constr_upd_split N M B gamma b_mu cw cpi cmu
    (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
    (aux_path n) (s_of n) (s_next_of n)

/-! ## Section 2. Stages 4–6: Gaussian Feature Averaging, 36-Term Expansion & 15 Collective OPs -/

def mat_mul_gram (_D K_dim : ℕ) (L_mat : Mat) : Mat :=
  fun i j => sumN K_dim (fun k => L_mat i k * L_mat j k)

def quad_form (D : ℕ) (K_cov : Mat) (q : Vec) : ℝ :=
  sumN D (fun i => sumN D (fun j => q i * K_cov i j * q j))

theorem eq08_gaussian_factor_quadratic_identity (D K_dim : ℕ) (L_mat : Mat) (q : Vec) :
    -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
    -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q := by
  congr 1
  unfold quad_form mat_mul_gram
  calc sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
    _ = sumN K_dim (fun k => sumN D (fun i => sumN D (fun j => (L_mat i k * q i) * (L_mat j k * q j)))) := by
          apply sumN_ext; intro k _
          have hsq : (sumN D (fun i => L_mat i k * q i)) ^ 2 =
              sumN D (fun i => L_mat i k * q i) * sumN D (fun j => L_mat j k * q j) := by ring
          rw [hsq, sumN_mul_prod]
    _ = sumN D (fun i => sumN K_dim (fun k => sumN D (fun j => (L_mat i k * q i) * (L_mat j k * q j)))) :=
          sumN_comm K_dim D _
    _ = sumN D (fun i => sumN D (fun j => q i * sumN K_dim (fun k => L_mat i k * L_mat j k) * q j)) := by
          apply sumN_ext; intro i _
          rw [sumN_comm]
          apply sumN_ext; intro j _
          rw [← sumN_scale_l, ← sumN_scale_r]
          apply sumN_ext; intro k _; ring

def kronecker_nat (s s' : ℕ) : ℝ := if s = s' then 1 else 0

theorem eq09_highdim_gram_kernel_expectation
    {Omega : Type*} (E : NormExpectation Omega)
    (M_r : ℕ) (x_coord : ℕ → ℝ) (z_rand : Omega → ℕ → ℕ → ℝ) (s s' : ℕ)
    (hM : 0 < M_r)
    (hz : ∀ j, j < M_r → E.E_val (fun w => z_rand w s j * z_rand w s' j) = kronecker_nat s s') :
    E.E_val (fun w =>
      1 * 1 + x_coord s * x_coord s' +
      sumN M_r (fun j => (z_rand w s j / Real.sqrt (M_r : ℝ)) * (z_rand w s' j / Real.sqrt (M_r : ℝ)))) =
    1 + x_coord s * x_coord s' + kronecker_nat s s' := by
  have hMr_pos : (0 : ℝ) < (M_r : ℝ) := Nat.cast_pos.mpr hM
  have hMr_ne : (M_r : ℝ) ≠ 0 := ne_of_gt hMr_pos
  have hsqrt_sq : Real.sqrt (M_r : ℝ) * Real.sqrt (M_r : ℝ) = (M_r : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hMr_pos)
  have hsqrt_ne : Real.sqrt (M_r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMr_pos)
  have hsum_lin : ∀ n (F : ℕ → Omega → ℝ),
      E.E_val (fun w => sumN n (fun j => F j w)) = sumN n (fun j => E.E_val (F j)) := by
    intro n
    induction n with
    | zero => intro F; exact E.E_const 0
    | succ k ih =>
      intro F
      simp only [sumN]
      rw [E_add, ih]
  have hrew :
      (fun w =>
        1 * 1 + x_coord s * x_coord s' +
        sumN M_r (fun j => (z_rand w s j / Real.sqrt (M_r : ℝ)) * (z_rand w s' j / Real.sqrt (M_r : ℝ)))) =
      (fun w =>
        1 * (1 + x_coord s * x_coord s') +
        (M_r : ℝ)⁻¹ * sumN M_r (fun j => z_rand w s j * z_rand w s' j)) := by
    ext w
    rw [← sumN_scale_l]
    congr 1
    · ring
    · apply sumN_ext; intro j _
      calc (z_rand w s j / Real.sqrt (M_r : ℝ)) * (z_rand w s' j / Real.sqrt (M_r : ℝ))
        _ = (Real.sqrt (M_r : ℝ) * Real.sqrt (M_r : ℝ))⁻¹ * (z_rand w s j * z_rand w s' j) := by
              field_simp
        _ = (M_r : ℝ)⁻¹ * (z_rand w s j * z_rand w s' j) := by rw [hsqrt_sq]
  rw [hrew, E.E_lin, E.E_const, hsum_lin]
  have hcsum : sumN M_r (fun j => E.E_val (fun w => z_rand w s j * z_rand w s' j)) =
      (M_r : ℝ) * kronecker_nat s s' := by
    calc sumN M_r (fun j => E.E_val (fun w => z_rand w s j * z_rand w s' j))
      _ = sumN M_r (fun _ => kronecker_nat s s') := sumN_ext _ _ _ hz
      _ = (M_r : ℝ) * kronecker_nat s s' := sumN_const M_r _
  rw [hcsum]
  field_simp

structure KernelBlocks where
  mat_pp    : Mat
  mat_pp'   : Mat
  mat_p'p'  : Mat
  mat_ppsi  : Mat
  mat_p'psi : Mat
  mat_ss    : Mat

def blin (D1 D2 : ℕ) (A : Mat) (u v : Vec) : ℝ :=
  sumN D1 (fun i => sumN D2 (fun j => u i * A i j * v j))

theorem blin_sym (D : ℕ) (A : Mat) (u v : Vec)
    (hsym : ∀ i j, i < D → j < D → A i j = A j i) :
    blin D D A u v = blin D D A v u := by
  unfold blin
  rw [sumN_comm]
  apply sumN_ext; intro i hi
  apply sumN_ext; intro j hj
  rw [hsym j i hj hi]; ring

theorem blin_scale_l (D1 D2 : ℕ) (A : Mat) (c : ℝ) (u v : Vec) :
    blin D1 D2 A (fun i => c * u i) v = c * blin D1 D2 A u v := by
  unfold blin; rw [← sumN_scale_l]; apply sumN_ext; intro i _
  rw [← sumN_scale_l]; apply sumN_ext; intro j _; ring

theorem blin_scale_r (D1 D2 : ℕ) (A : Mat) (c : ℝ) (u v : Vec) :
    blin D1 D2 A u (fun j => c * v j) = c * blin D1 D2 A u v := by
  unfold blin; rw [← sumN_scale_l]; apply sumN_ext; intro i _
  rw [← sumN_scale_l]; apply sumN_ext; intro j _; ring

theorem blin_lin3_l (D1 D2 : ℕ) (A : Mat) (a1 a2 a3 : ℝ) (u1 u2 u3 v : Vec) :
    blin D1 D2 A (fun i => a1 * u1 i + a2 * u2 i + a3 * u3 i) v =
    a1 * blin D1 D2 A u1 v + a2 * blin D1 D2 A u2 v + a3 * blin D1 D2 A u3 v := by
  unfold blin
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro i _
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro j _; ring

theorem blin_lin4_l (D1 D2 : ℕ) (A : Mat) (b1 b2 b3 b4 : ℝ) (u1 u2 u3 u4 v : Vec) :
    blin D1 D2 A (fun i => b1 * u1 i + b2 * u2 i + b3 * u3 i + b4 * u4 i) v =
    b1 * blin D1 D2 A u1 v + b2 * blin D1 D2 A u2 v + b3 * blin D1 D2 A u3 v + b4 * blin D1 D2 A u4 v := by
  unfold blin
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro i _
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro j _; ring

theorem blin_lin3_r (D1 D2 : ℕ) (A : Mat) (a1 a2 a3 : ℝ) (u v1 v2 v3 : Vec) :
    blin D1 D2 A u (fun j => a1 * v1 j + a2 * v2 j + a3 * v3 j) =
    a1 * blin D1 D2 A u v1 + a2 * blin D1 D2 A u v2 + a3 * blin D1 D2 A u v3 := by
  unfold blin
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro i _
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro j _; ring

theorem blin_lin4_r (D1 D2 : ℕ) (A : Mat) (b1 b2 b3 b4 : ℝ) (u v1 v2 v3 v4 : Vec) :
    blin D1 D2 A u (fun j => b1 * v1 j + b2 * v2 j + b3 * v3 j + b4 * v4 j) =
    b1 * blin D1 D2 A u v1 + b2 * blin D1 D2 A u v2 + b3 * blin D1 D2 A u v3 + b4 * blin D1 D2 A u v4 := by
  unfold blin
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro i _
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_scale_l, ← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext; intro j _; ring

def S_GA_compact_LHS
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3) : ℝ :=
  let J_phi := fun i => (cw * Fw) * Xhat.p_w i + (yD * inv_sN) * w_R i + (-yD * inv_sN) * X.p_w i
  let J_phi' := fun i => (gamma * yD * inv_sN) * X.p_w i
  let J_psi := fun j =>
    (cpi * Fpi) * Xhat.p_pi j + (cmu * Fmu) * Xhat.p_mu j +
    (ytau * inv_sM) * X.p_mu j + (-ytau * inv_sM) * X.p_pi j
  (-(1 / 2)) * (
      blin N N KB.mat_pp J_phi J_phi
    + blin N N KB.mat_p'p' J_phi' J_phi'
    + blin M M KB.mat_ss J_psi J_psi
    + 2 * blin N N KB.mat_pp' J_phi J_phi'
    + 2 * blin N M KB.mat_ppsi J_phi J_psi
    + 2 * blin N M KB.mat_p'psi J_phi' J_psi)

def S_GA_expanded_RHS
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3) : ℝ :=
  let w := X.p_w
  let th_pi := X.p_pi
  let th_mu := X.p_mu
  let what := Xhat.p_w
  let thhat_pi := Xhat.p_pi
  let thhat_mu := Xhat.p_mu
  (-(1 / 2)) * (cw * Fw) ^ 2 * blin N N KB.mat_pp what what
  - (cw * Fw) * (yD * inv_sN) * blin N N KB.mat_pp what w_R
  + (cw * Fw) * (yD * inv_sN) * blin N N KB.mat_pp what w
  - (1 / 2) * (yD * inv_sN) ^ 2 * blin N N KB.mat_pp w_R w_R
  + (yD * inv_sN) ^ 2 * blin N N KB.mat_pp w_R w
  - (1 / 2) * (yD * inv_sN) ^ 2 * blin N N KB.mat_pp w w
  - (1 / 2) * (gamma * yD * inv_sN) ^ 2 * blin N N KB.mat_p'p' w w
  - (cw * Fw) * (gamma * yD * inv_sN) * blin N N KB.mat_pp' what w
  - (yD * inv_sN) * (gamma * yD * inv_sN) * blin N N KB.mat_pp' w_R w
  + (yD * inv_sN) * (gamma * yD * inv_sN) * blin N N KB.mat_pp' w w
  - (1 / 2) * (cpi * Fpi) ^ 2 * blin M M KB.mat_ss thhat_pi thhat_pi
  - (cpi * Fpi) * (cmu * Fmu) * blin M M KB.mat_ss thhat_pi thhat_mu
  - (cpi * Fpi) * (ytau * inv_sM) * blin M M KB.mat_ss thhat_pi th_mu
  + (cpi * Fpi) * (ytau * inv_sM) * blin M M KB.mat_ss thhat_pi th_pi
  - (1 / 2) * (cmu * Fmu) ^ 2 * blin M M KB.mat_ss thhat_mu thhat_mu
  - (cmu * Fmu) * (ytau * inv_sM) * blin M M KB.mat_ss thhat_mu th_mu
  + (cmu * Fmu) * (ytau * inv_sM) * blin M M KB.mat_ss thhat_mu th_pi
  - (1 / 2) * (ytau * inv_sM) ^ 2 * blin M M KB.mat_ss th_mu th_mu
  + (ytau * inv_sM) ^ 2 * blin M M KB.mat_ss th_mu th_pi
  - (1 / 2) * (ytau * inv_sM) ^ 2 * blin M M KB.mat_ss th_pi th_pi
  - (cw * Fw) * (cpi * Fpi) * blin N M KB.mat_ppsi what thhat_pi
  - (cw * Fw) * (cmu * Fmu) * blin N M KB.mat_ppsi what thhat_mu
  - (cw * Fw) * (ytau * inv_sM) * blin N M KB.mat_ppsi what th_mu
  + (cw * Fw) * (ytau * inv_sM) * blin N M KB.mat_ppsi what th_pi
  - (yD * inv_sN) * (cpi * Fpi) * blin N M KB.mat_ppsi w_R thhat_pi
  - (yD * inv_sN) * (cmu * Fmu) * blin N M KB.mat_ppsi w_R thhat_mu
  - (yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_ppsi w_R th_mu
  + (yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_ppsi w_R th_pi
  + (yD * inv_sN) * (cpi * Fpi) * blin N M KB.mat_ppsi w thhat_pi
  + (yD * inv_sN) * (cmu * Fmu) * blin N M KB.mat_ppsi w thhat_mu
  + (yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_ppsi w th_mu
  - (yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_ppsi w th_pi
  - (gamma * yD * inv_sN) * (cpi * Fpi) * blin N M KB.mat_p'psi w thhat_pi
  - (gamma * yD * inv_sN) * (cmu * Fmu) * blin N M KB.mat_p'psi w thhat_mu
  - (gamma * yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_p'psi w th_mu
  + (gamma * yD * inv_sN) * (ytau * inv_sM) * blin N M KB.mat_p'psi w th_pi

theorem eq10_post_feature_average_36_term_expansion
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat := by
  unfold S_GA_compact_LHS S_GA_expanded_RHS
  simp only [blin_lin3_l, blin_lin4_l, blin_scale_l, blin_lin3_r, blin_lin4_r, blin_scale_r]
  rw [blin_sym N KB.mat_pp w_R Xhat.p_w hsym_pp]
  rw [blin_sym N KB.mat_pp X.p_w Xhat.p_w hsym_pp]
  rw [blin_sym N KB.mat_pp X.p_w w_R hsym_pp]
  rw [blin_sym M KB.mat_ss Xhat.p_mu Xhat.p_pi hsym_ss]
  rw [blin_sym M KB.mat_ss X.p_mu Xhat.p_pi hsym_ss]
  rw [blin_sym M KB.mat_ss X.p_pi Xhat.p_pi hsym_ss]
  rw [blin_sym M KB.mat_ss X.p_mu Xhat.p_mu hsym_ss]
  rw [blin_sym M KB.mat_ss X.p_pi Xhat.p_mu hsym_ss]
  rw [blin_sym M KB.mat_ss X.p_pi X.p_mu hsym_ss]
  ring

def h_DD (N : ℕ) (KB : KernelBlocks) (inv_N gamma : ℝ) (w_R w : Vec) : ℝ :=
  inv_N * (  blin N N KB.mat_pp w_R w_R
           - 2 * blin N N KB.mat_pp w_R w
           + blin N N KB.mat_pp w w
           + 2 * gamma * blin N N KB.mat_pp' w_R w
           - 2 * gamma * blin N N KB.mat_pp' w w
           + gamma ^ 2 * blin N N KB.mat_p'p' w w)

def h_Dtau (N M : ℕ) (KB : KernelBlocks) (inv_sNM gamma : ℝ) (w_R w th_pi th_mu : Vec) : ℝ :=
  inv_sNM * (  blin N M KB.mat_ppsi w_R th_mu
             - blin N M KB.mat_ppsi w_R th_pi
             - blin N M KB.mat_ppsi w th_mu
             + blin N M KB.mat_ppsi w th_pi
             + gamma * blin N M KB.mat_p'psi w th_mu
             - gamma * blin N M KB.mat_p'psi w th_pi)

def h_tautau (M : ℕ) (KB : KernelBlocks) (inv_M : ℝ) (th_pi th_mu : Vec) : ℝ :=
  inv_M * (  blin M M KB.mat_ss th_mu th_mu
           - 2 * blin M M KB.mat_ss th_mu th_pi
           + blin M M KB.mat_ss th_pi th_pi)

def r_wD (N : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w what : Vec) : ℝ :=
  inv_sN * (  blin N N KB.mat_pp what w_R
            - blin N N KB.mat_pp what w
            + gamma * blin N N KB.mat_pp' what w)

def r_wtau (N M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (what th_pi th_mu : Vec) : ℝ :=
  inv_sM * (blin N M KB.mat_ppsi what th_mu - blin N M KB.mat_ppsi what th_pi)

def r_piD (N M : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w thhat_pi : Vec) : ℝ :=
  inv_sN * (  blin N M KB.mat_ppsi w_R thhat_pi
            - blin N M KB.mat_ppsi w thhat_pi
            + gamma * blin N M KB.mat_p'psi w thhat_pi)

def r_pitau (M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (th_pi th_mu thhat_pi : Vec) : ℝ :=
  inv_sM * (blin M M KB.mat_ss thhat_pi th_mu - blin M M KB.mat_ss thhat_pi th_pi)

def r_muD (N M : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w thhat_mu : Vec) : ℝ :=
  inv_sN * (  blin N M KB.mat_ppsi w_R thhat_mu
            - blin N M KB.mat_ppsi w thhat_mu
            + gamma * blin N M KB.mat_p'psi w thhat_mu)

def r_mutau (M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (th_pi th_mu thhat_mu : Vec) : ℝ :=
  inv_sM * (blin M M KB.mat_ss thhat_mu th_mu - blin M M KB.mat_ss thhat_mu th_pi)

theorem eq11_S_GA_grouped_by_order_parameters
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3) :
    let inv_N := inv_sN ^ 2
    let inv_M := inv_sM ^ 2
    let inv_sNM := inv_sN * inv_sM
    let w := X.p_w; let th_pi := X.p_pi; let th_mu := X.p_mu
    let what := Xhat.p_w; let thhat_pi := Xhat.p_pi; let thhat_mu := Xhat.p_mu
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB inv_N gamma w_R w
       - yD * ytau * h_Dtau N M KB inv_sNM gamma w_R w th_pi th_mu
       - (1 / 2) * ytau ^ 2 * h_tautau M KB inv_M th_pi th_mu)
    + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R w what
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM what th_pi th_mu
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R w thhat_pi
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM th_pi th_mu thhat_pi
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R w thhat_mu
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM th_pi th_mu thhat_mu)
    + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp what what
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss thhat_pi thhat_pi
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss thhat_mu thhat_mu
       - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi what thhat_pi
       - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi what thhat_mu
       - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss thhat_pi thhat_mu) := by
  dsimp only
  unfold S_GA_expanded_RHS h_DD h_Dtau h_tautau r_wD r_wtau r_piD r_pitau r_muD r_mutau
  ring

structure CollectiveOP where
  H_DD : ℝ
  H_Dtau : ℝ
  H_tautau : ℝ
  U_wD : ℝ
  U_wtau : ℝ
  U_piD : ℝ
  U_pitau : ℝ
  U_muD : ℝ
  U_mutau : ℝ
  Q_ww : ℝ
  Q_pipi : ℝ
  Q_mumu : ℝ
  Q_wpi : ℝ
  Q_wmu : ℝ
  Q_pimu : ℝ

structure ConjugateOP where
  LH_DD : ℝ
  LH_Dtau : ℝ
  LH_tautau : ℝ
  LU_wD : ℝ
  LU_wtau : ℝ
  LU_piD : ℝ
  LU_pitau : ℝ
  LU_muD : ℝ
  LU_mutau : ℝ
  LQ_ww : ℝ
  LQ_pipi : ℝ
  LQ_mumu : ℝ
  LQ_wpi : ℝ
  LQ_wmu : ℝ
  LQ_pimu : ℝ

def S_collective_pair (B_real : ℝ) (OP : CollectiveOP) (L : ConjugateOP) : ℝ :=
    (B_real / 2) * (L.LH_DD * OP.H_DD + 2 * L.LH_Dtau * OP.H_Dtau + L.LH_tautau * OP.H_tautau)
  + B_real * (  L.LU_wD * OP.U_wD + L.LU_wtau * OP.U_wtau
              + L.LU_piD * OP.U_piD + L.LU_pitau * OP.U_pitau
              + L.LU_muD * OP.U_muD + L.LU_mutau * OP.U_mutau)
  + (B_real / 2) * (  L.LQ_ww * OP.Q_ww + L.LQ_pipi * OP.Q_pipi + L.LQ_mumu * OP.Q_mumu
                    + 2 * L.LQ_wpi * OP.Q_wpi + 2 * L.LQ_wmu * OP.Q_wmu + 2 * L.LQ_pimu * OP.Q_pimu)

def S_AC_exponent
    (N M : ℕ) (KB : KernelBlocks) (B_real inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3) (OP : CollectiveOP) (L : ConjugateOP) : ℝ :=
  let inv_N := inv_sN ^ 2
  let inv_M := inv_sM ^ 2
  let inv_sNM := inv_sN * inv_sM
  let w := X.p_w
  let th_pi := X.p_pi
  let th_mu := X.p_mu
  let what := Xhat.p_w
  let thhat_pi := Xhat.p_pi
  let thhat_mu := Xhat.p_mu
  (-(B_real / 2)) * (  L.LH_DD * h_DD N KB inv_N gamma w_R w
                   + 2 * L.LH_Dtau * h_Dtau N M KB inv_sNM gamma w_R w th_pi th_mu
                   + L.LH_tautau * h_tautau M KB inv_M th_pi th_mu)
  - B_real * (  L.LU_wD * r_wD N KB inv_sN gamma w_R w what
              + L.LU_wtau * r_wtau N M KB inv_sM what th_pi th_mu
              + L.LU_piD * r_piD N M KB inv_sN gamma w_R w thhat_pi
              + L.LU_pitau * r_pitau M KB inv_sM th_pi th_mu thhat_pi
              + L.LU_muD * r_muD N M KB inv_sN gamma w_R w thhat_mu
              + L.LU_mutau * r_mutau M KB inv_sM th_pi th_mu thhat_mu)
  - (1 / 2) * (  kw ^ 2 * OP.Q_ww * blin N N KB.mat_pp what what
               + kpi ^ 2 * OP.Q_pipi * blin M M KB.mat_ss thhat_pi thhat_pi
               + kmu ^ 2 * OP.Q_mumu * blin M M KB.mat_ss thhat_mu thhat_mu
               + 2 * kw * kpi * OP.Q_wpi * blin N M KB.mat_ppsi what thhat_pi
               + 2 * kw * kmu * OP.Q_wmu * blin N M KB.mat_ppsi what thhat_mu
               + 2 * kpi * kmu * OP.Q_pimu * blin M M KB.mat_ss thhat_pi thhat_mu)

def S_traj_single_exponent
    (cw cpi cmu yD ytau Fw Fpi Fmu : ℝ) (OP : CollectiveOP) (L : ConjugateOP) : ℝ :=
  (-(1 / 2)) * (yD ^ 2 * OP.H_DD + 2 * yD * ytau * OP.H_Dtau + ytau ^ 2 * OP.H_tautau)
  - (  cw * Fw * (OP.U_wD * yD + OP.U_wtau * ytau)
     + cpi * Fpi * (OP.U_piD * yD + OP.U_pitau * ytau)
     + cmu * Fmu * (OP.U_muD * yD + OP.U_mutau * ytau))
  - (1 / 2) * (  L.LQ_ww * Fw * Fw + L.LQ_pipi * Fpi * Fpi + L.LQ_mumu * Fmu * Fmu
               + 2 * L.LQ_wpi * Fw * Fpi + 2 * L.LQ_wmu * Fw * Fmu + 2 * L.LQ_pimu * Fpi * Fmu)

theorem eq12_macro_action_three_part_split
    (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B) :
    let B_r := (B : ℝ)
    let cw := kw / Real.sqrt B_r
    let cpi := kpi / Real.sqrt B_r
    let cmu := kmu / Real.sqrt B_r
    OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
    OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
    OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
    OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
    OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
    OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
    OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
    OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
    OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
    B_r * OP.Q_ww = sumN B (fun b => Fw b * Fw b) →
    B_r * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b) →
    B_r * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b) →
    B_r * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b) →
    B_r * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b) →
    B_r * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b) →
    S_collective_pair B_r OP L +
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat) := by
  dsimp only
  intro hdd hdt htt hwd hwt hpd hpt hmd hmt hqww hqpp hqmm hqwp hqwm hqpm
  set B_r : ℝ := (B : ℝ)
  have hBpos : 0 < B_r := Nat.cast_pos.mpr hB
  have hBne : B_r ≠ 0 := ne_of_gt hBpos
  have hsqrtB_sq : Real.sqrt B_r * Real.sqrt B_r = B_r := Real.mul_self_sqrt (le_of_lt hBpos)
  have hsqrtB_ne : Real.sqrt B_r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBpos)
  have hsq_div : ∀ a b_v : ℝ, (a / Real.sqrt B_r) * (b_v / Real.sqrt B_r) = (a * b_v) / B_r := by
    intro a b_v
    calc (a / Real.sqrt B_r) * (b_v / Real.sqrt B_r)
      _ = (a * b_v) / (Real.sqrt B_r * Real.sqrt B_r) := by ring
      _ = (a * b_v) / B_r := by rw [hsqrtB_sq]
  have hrhs :
      sumN B (fun b =>
        S_GA_expanded_RHS N M KB (kw / Real.sqrt B_r) (Fw b) (yD b) inv_sN gamma
          (kpi / Real.sqrt B_r) (Fpi b) (kmu / Real.sqrt B_r) (Fmu b) (ytau b) inv_sM w_R X Xhat) =
      sumN B (fun b =>
        -(1 / 2) * ((yD b) ^ 2 * OP.H_DD + 2 * yD b * ytau b * OP.H_Dtau + (ytau b) ^ 2 * OP.H_tautau)
        - (  (kw / Real.sqrt B_r) * Fw b * (OP.U_wD * yD b + OP.U_wtau * ytau b)
           + (kpi / Real.sqrt B_r) * Fpi b * (OP.U_piD * yD b + OP.U_pitau * ytau b)
           + (kmu / Real.sqrt B_r) * Fmu b * (OP.U_muD * yD b + OP.U_mutau * ytau b))) +
      sumN B (fun b =>
        (-(1 / 2) * (kw * kw / B_r) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w) * (Fw b * Fw b) +
        (-(1 / 2) * (kpi * kpi / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi) * (Fpi b * Fpi b) +
        (-(1 / 2) * (kmu * kmu / B_r) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu) * (Fmu b * Fmu b) +
        (-(kw * kpi / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi) * (Fw b * Fpi b) +
        (-(kw * kmu / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu) * (Fw b * Fmu b) +
        (-(kpi * kmu / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) * (Fpi b * Fmu b)) := by
    rw [← sumN_plus]
    apply sumN_ext; intro b _
    rw [eq11_S_GA_grouped_by_order_parameters]
    rw [← hdd, ← hdt, ← htt, ← hwd, ← hwt, ← hpd, ← hpt, ← hmd, ← hmt]
    have hkw2 : (kw / Real.sqrt B_r) ^ 2 = kw * kw / B_r := by
      calc (kw / Real.sqrt B_r) ^ 2 = (kw / Real.sqrt B_r) * (kw / Real.sqrt B_r) := by ring
        _ = kw * kw / B_r := hsq_div kw kw
    have hkpi2 : (kpi / Real.sqrt B_r) ^ 2 = kpi * kpi / B_r := by
      calc (kpi / Real.sqrt B_r) ^ 2 = (kpi / Real.sqrt B_r) * (kpi / Real.sqrt B_r) := by ring
        _ = kpi * kpi / B_r := hsq_div kpi kpi
    have hkmu2 : (kmu / Real.sqrt B_r) ^ 2 = kmu * kmu / B_r := by
      calc (kmu / Real.sqrt B_r) ^ 2 = (kmu / Real.sqrt B_r) * (kmu / Real.sqrt B_r) := by ring
        _ = kmu * kmu / B_r := hsq_div kmu kmu
    rw [hkw2, hkpi2, hkmu2, hsq_div kw kpi, hsq_div kw kmu, hsq_div kpi kmu]
    ring
  have hlhs_traj :
      sumN B (fun b => S_traj_single_exponent (kw / Real.sqrt B_r) (kpi / Real.sqrt B_r) (kmu / Real.sqrt B_r)
                        (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
      sumN B (fun b =>
        -(1 / 2) * ((yD b) ^ 2 * OP.H_DD + 2 * yD b * ytau b * OP.H_Dtau + (ytau b) ^ 2 * OP.H_tautau)
        - (  (kw / Real.sqrt B_r) * Fw b * (OP.U_wD * yD b + OP.U_wtau * ytau b)
           + (kpi / Real.sqrt B_r) * Fpi b * (OP.U_piD * yD b + OP.U_pitau * ytau b)
           + (kmu / Real.sqrt B_r) * Fmu b * (OP.U_muD * yD b + OP.U_mutau * ytau b))) +
      (-(1 / 2) * L.LQ_ww * sumN B (fun b => Fw b * Fw b)
       - (1 / 2) * L.LQ_pipi * sumN B (fun b => Fpi b * Fpi b)
       - (1 / 2) * L.LQ_mumu * sumN B (fun b => Fmu b * Fmu b)
       - L.LQ_wpi * sumN B (fun b => Fw b * Fpi b)
       - L.LQ_wmu * sumN B (fun b => Fw b * Fmu b)
       - L.LQ_pimu * sumN B (fun b => Fpi b * Fmu b)) := by
    unfold S_traj_single_exponent
    have hq_sum :
        (-(1 / 2) * L.LQ_ww * sumN B (fun b => Fw b * Fw b)
         - (1 / 2) * L.LQ_pipi * sumN B (fun b => Fpi b * Fpi b)
         - (1 / 2) * L.LQ_mumu * sumN B (fun b => Fmu b * Fmu b)
         - L.LQ_wpi * sumN B (fun b => Fw b * Fpi b)
         - L.LQ_wmu * sumN B (fun b => Fw b * Fmu b)
         - L.LQ_pimu * sumN B (fun b => Fpi b * Fmu b)) =
        sumN B (fun b =>
          -(1 / 2) * (L.LQ_ww * Fw b * Fw b + L.LQ_pipi * Fpi b * Fpi b + L.LQ_mumu * Fmu b * Fmu b +
                      2 * L.LQ_wpi * Fw b * Fpi b + 2 * L.LQ_wmu * Fw b * Fmu b + 2 * L.LQ_pimu * Fpi b * Fmu b)) := by
      have h1 : -(1 / 2) * L.LQ_ww * sumN B (fun b => Fw b * Fw b) =
          sumN B (fun b => (-(1 / 2) * L.LQ_ww) * (Fw b * Fw b)) := (sumN_scale_l B _ _).symm
      have h2 : (1 / 2) * L.LQ_pipi * sumN B (fun b => Fpi b * Fpi b) =
          sumN B (fun b => ((1 / 2) * L.LQ_pipi) * (Fpi b * Fpi b)) := (sumN_scale_l B _ _).symm
      have h3 : (1 / 2) * L.LQ_mumu * sumN B (fun b => Fmu b * Fmu b) =
          sumN B (fun b => ((1 / 2) * L.LQ_mumu) * (Fmu b * Fmu b)) := (sumN_scale_l B _ _).symm
      have h4 : L.LQ_wpi * sumN B (fun b => Fw b * Fpi b) =
          sumN B (fun b => L.LQ_wpi * (Fw b * Fpi b)) := (sumN_scale_l B _ _).symm
      have h5 : L.LQ_wmu * sumN B (fun b => Fw b * Fmu b) =
          sumN B (fun b => L.LQ_wmu * (Fw b * Fmu b)) := (sumN_scale_l B _ _).symm
      have h6 : L.LQ_pimu * sumN B (fun b => Fpi b * Fmu b) =
          sumN B (fun b => L.LQ_pimu * (Fpi b * Fmu b)) := (sumN_scale_l B _ _).symm
      rw [h1, h2, h3, h4, h5, h6, ← sumN_minus, ← sumN_minus, ← sumN_minus, ← sumN_minus, ← sumN_minus]
      apply sumN_ext; intro b _; ring
    rw [hq_sum, ← sumN_plus]
    apply sumN_ext; intro b _; ring
  have hrhs_q :
      sumN B (fun b =>
        (-(1 / 2) * (kw * kw / B_r) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w) * (Fw b * Fw b) +
        (-(1 / 2) * (kpi * kpi / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi) * (Fpi b * Fpi b) +
        (-(1 / 2) * (kmu * kmu / B_r) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu) * (Fmu b * Fmu b) +
        (-(kw * kpi / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi) * (Fw b * Fpi b) +
        (-(kw * kmu / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu) * (Fw b * Fmu b) +
        (-(kpi * kmu / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) * (Fpi b * Fmu b)) =
      (-(1 / 2) * (kw * kw / B_r) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w) * (B_r * OP.Q_ww) +
      (-(1 / 2) * (kpi * kpi / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi) * (B_r * OP.Q_pipi) +
      (-(1 / 2) * (kmu * kmu / B_r) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu) * (B_r * OP.Q_mumu) +
      (-(kw * kpi / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi) * (B_r * OP.Q_wpi) +
      (-(kw * kmu / B_r) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu) * (B_r * OP.Q_wmu) +
      (-(kpi * kmu / B_r) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) * (B_r * OP.Q_pimu) := by
    simp only [sumN_plus, sumN_scale_l]
    rw [← hqww, ← hqpp, ← hqmm, ← hqwp, ← hqwm, ← hqpm]
  rw [hrhs, hrhs_q, hlhs_traj]
  rw [← hqww, ← hqpp, ← hqmm, ← hqwp, ← hqwm, ← hqpm]
  dsimp only [S_collective_pair, S_AC_exponent]
  rw [← hdd, ← hdt, ← htt, ← hwd, ← hwt, ← hpd, ← hpt, ← hmd, ← hmt]
  field_simp
  ring

/-! ## Section 3. Stages 7–8: Saddle Stationarity, MSRJD Causality, and HST Completions of Squares -/

def add_Conj (L1 L2 : ConjugateOP) : ConjugateOP :=
  { LH_DD := L1.LH_DD + L2.LH_DD, LH_Dtau := L1.LH_Dtau + L2.LH_Dtau, LH_tautau := L1.LH_tautau + L2.LH_tautau
    LU_wD := L1.LU_wD + L2.LU_wD, LU_wtau := L1.LU_wtau + L2.LU_wtau
    LU_piD := L1.LU_piD + L2.LU_piD, LU_pitau := L1.LU_pitau + L2.LU_pitau
    LU_muD := L1.LU_muD + L2.LU_muD, LU_mutau := L1.LU_mutau + L2.LU_mutau
    LQ_ww := L1.LQ_ww + L2.LQ_ww, LQ_pipi := L1.LQ_pipi + L2.LQ_pipi, LQ_mumu := L1.LQ_mumu + L2.LQ_mumu
    LQ_wpi := L1.LQ_wpi + L2.LQ_wpi, LQ_wmu := L1.LQ_wmu + L2.LQ_wmu, LQ_pimu := L1.LQ_pimu + L2.LQ_pimu }

def scale_Conj (t : ℝ) (L : ConjugateOP) : ConjugateOP :=
  { LH_DD := t * L.LH_DD, LH_Dtau := t * L.LH_Dtau, LH_tautau := t * L.LH_tautau
    LU_wD := t * L.LU_wD, LU_wtau := t * L.LU_wtau
    LU_piD := t * L.LU_piD, LU_pitau := t * L.LU_pitau
    LU_muD := t * L.LU_muD, LU_mutau := t * L.LU_mutau
    LQ_ww := t * L.LQ_ww, LQ_pipi := t * L.LQ_pipi, LQ_mumu := t * L.LQ_mumu
    LQ_wpi := t * L.LQ_wpi, LQ_wmu := t * L.LQ_wmu, LQ_pimu := t * L.LQ_pimu }

theorem eq13_conjugate_variation_exact_difference
    (N M : ℕ) (KB : KernelBlocks) (B_r inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (w_R : Vec) (X Xhat : Param3) (OP : CollectiveOP) (L dL : ConjugateOP) (t : ℝ) :
    let L_t := add_Conj L (scale_Conj t dL)
    (S_collective_pair B_r OP L_t - S_collective_pair B_r OP L) +
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L_t -
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L) +
    B_r * (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP L_t -
           S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP L) =
    t * (
        (B_r / 2) * (  dL.LH_DD * (OP.H_DD - h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
                     + 2 * dL.LH_Dtau * (OP.H_Dtau - h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
                     + dL.LH_tautau * (OP.H_tautau - h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu))
      + B_r * (  dL.LU_wD * (OP.U_wD - r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
               + dL.LU_wtau * (OP.U_wtau - r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
               + dL.LU_piD * (OP.U_piD - r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
               + dL.LU_pitau * (OP.U_pitau - r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
               + dL.LU_muD * (OP.U_muD - r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
               + dL.LU_mutau * (OP.U_mutau - r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu))
      + (B_r / 2) * (  dL.LQ_ww * (OP.Q_ww - Fw * Fw)
                     + dL.LQ_pipi * (OP.Q_pipi - Fpi * Fpi)
                     + dL.LQ_mumu * (OP.Q_mumu - Fmu * Fmu)
                     + 2 * dL.LQ_wpi * (OP.Q_wpi - Fw * Fpi)
                     + 2 * dL.LQ_wmu * (OP.Q_wmu - Fw * Fmu)
                     + 2 * dL.LQ_pimu * (OP.Q_pimu - Fpi * Fmu))) := by
  dsimp only
  unfold S_collective_pair S_AC_exponent S_traj_single_exponent add_Conj scale_Conj
  dsimp only
  ring

theorem eq14_saddle_stationarity_iff_self_consistent_OPs
    (B_r : ℝ) (OP : CollectiveOP)
    (Eh_DD Eh_Dtau Eh_tautau
     Er_wD Er_wtau Er_piD Er_pitau Er_muD Er_mutau
     EF_ww EF_pipi EF_mumu EF_wpi EF_wmu EF_pimu : ℝ)
    (hB : 0 < B_r) :
    (∀ dL : ConjugateOP,
        (B_r / 2) * (  dL.LH_DD * (OP.H_DD - Eh_DD)
                     + 2 * dL.LH_Dtau * (OP.H_Dtau - Eh_Dtau)
                     + dL.LH_tautau * (OP.H_tautau - Eh_tautau))
      + B_r * (  dL.LU_wD * (OP.U_wD - Er_wD)
               + dL.LU_wtau * (OP.U_wtau - Er_wtau)
               + dL.LU_piD * (OP.U_piD - Er_piD)
               + dL.LU_pitau * (OP.U_pitau - Er_pitau)
               + dL.LU_muD * (OP.U_muD - Er_muD)
               + dL.LU_mutau * (OP.U_mutau - Er_mutau))
      + (B_r / 2) * (  dL.LQ_ww * (OP.Q_ww - EF_ww)
                     + dL.LQ_pipi * (OP.Q_pipi - EF_pipi)
                     + dL.LQ_mumu * (OP.Q_mumu - EF_mumu)
                     + 2 * dL.LQ_wpi * (OP.Q_wpi - EF_wpi)
                     + 2 * dL.LQ_wmu * (OP.Q_wmu - EF_wmu)
                     + 2 * dL.LQ_pimu * (OP.Q_pimu - EF_pimu)) = 0) ↔
    (OP.H_DD = Eh_DD ∧ OP.H_Dtau = Eh_Dtau ∧ OP.H_tautau = Eh_tautau ∧
     OP.U_wD = Er_wD ∧ OP.U_wtau = Er_wtau ∧
     OP.U_piD = Er_piD ∧ OP.U_pitau = Er_pitau ∧
     OP.U_muD = Er_muD ∧ OP.U_mutau = Er_mutau ∧
     OP.Q_ww = EF_ww ∧ OP.Q_pipi = EF_pipi ∧ OP.Q_mumu = EF_mumu ∧
     OP.Q_wpi = EF_wpi ∧ OP.Q_wmu = EF_wmu ∧ OP.Q_pimu = EF_pimu) := by
  have hBne : B_r ≠ 0 := ne_of_gt hB
  have hBh : B_r / 2 ≠ 0 := by linarith
  constructor
  · intro hall
    have e1 : OP.H_DD = Eh_DD := by
      have h := hall ⟨1,0,0, 0,0,0,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : (B_r / 2) * (OP.H_DD - Eh_DD) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBh)
    have e2 : OP.H_Dtau = Eh_Dtau := by
      have h := hall ⟨0,1,0, 0,0,0,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.H_Dtau - Eh_Dtau) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e3 : OP.H_tautau = Eh_tautau := by
      have h := hall ⟨0,0,1, 0,0,0,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : (B_r / 2) * (OP.H_tautau - Eh_tautau) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBh)
    have e4 : OP.U_wD = Er_wD := by
      have h := hall ⟨0,0,0, 1,0,0,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_wD - Er_wD) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e5 : OP.U_wtau = Er_wtau := by
      have h := hall ⟨0,0,0, 0,1,0,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_wtau - Er_wtau) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e6 : OP.U_piD = Er_piD := by
      have h := hall ⟨0,0,0, 0,0,1,0,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_piD - Er_piD) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e7 : OP.U_pitau = Er_pitau := by
      have h := hall ⟨0,0,0, 0,0,0,1,0,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_pitau - Er_pitau) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e8 : OP.U_muD = Er_muD := by
      have h := hall ⟨0,0,0, 0,0,0,0,1,0, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_muD - Er_muD) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e9 : OP.U_mutau = Er_mutau := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,1, 0,0,0,0,0,0⟩; dsimp only at h
      have h' : B_r * (OP.U_mutau - Er_mutau) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e10 : OP.Q_ww = EF_ww := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 1,0,0,0,0,0⟩; dsimp only at h
      have h' : (B_r / 2) * (OP.Q_ww - EF_ww) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBh)
    have e11 : OP.Q_pipi = EF_pipi := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 0,1,0,0,0,0⟩; dsimp only at h
      have h' : (B_r / 2) * (OP.Q_pipi - EF_pipi) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBh)
    have e12 : OP.Q_mumu = EF_mumu := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 0,0,1,0,0,0⟩; dsimp only at h
      have h' : (B_r / 2) * (OP.Q_mumu - EF_mumu) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBh)
    have e13 : OP.Q_wpi = EF_wpi := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 0,0,0,1,0,0⟩; dsimp only at h
      have h' : B_r * (OP.Q_wpi - EF_wpi) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e14 : OP.Q_wmu = EF_wmu := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 0,0,0,0,1,0⟩; dsimp only at h
      have h' : B_r * (OP.Q_wmu - EF_wmu) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    have e15 : OP.Q_pimu = EF_pimu := by
      have h := hall ⟨0,0,0, 0,0,0,0,0,0, 0,0,0,0,0,1⟩; dsimp only at h
      have h' : B_r * (OP.Q_pimu - EF_pimu) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hBne)
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  · intro h_eq dL
    rcases h_eq with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]; ring

theorem eq15_msrjd_causal_unit_normalization_zero_response
    {Omega0 : Type*} (E0 : NormExpectation Omega0)
    (K_future : Omega0 → ℝ → ℝ) (g_obs : Omega0 → ℝ)
    (hnorm : ∀ w0 eps, K_future w0 eps = 1) :
    ∀ eps, eps ≠ 0 →
      E0.E_val (fun w0 => g_obs w0 * ((K_future w0 eps - K_future w0 0) / eps)) = 0 := by
  intro eps heps
  calc E0.E_val (fun w0 => g_obs w0 * ((K_future w0 eps - K_future w0 0) / eps))
    _ = E0.E_val (fun _ => 0) := by
          apply E0.E_ext; intro w0; rw [hnorm, hnorm]; simp
    _ = 0 := E0.E_const 0

def zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ) : CollectiveOP :=
  ⟨Hdd, Hdt, Htt, 0, 0, 0, 0, 0, 0, Qww, Qpp, Qmm, Qwp, Qwm, Qpm⟩

def zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) : ConjugateOP :=
  ⟨0, 0, 0, LUwd, LUwt, LUpd, LUpt, LUmd, LUmt, 0, 0, 0, 0, 0, 0⟩

theorem eq16_causal_saddle_traj_and_susceptibility_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r OP0 L0 = 0 ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
      -B_r * (  LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w
              + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
              + LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi
              + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
              + LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu
              + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      - (1 / 2) * (  kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w
                   + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi
                   + kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
                   + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi
                   + 2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu
                   + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) := by
  dsimp only [zero_U_OP, zero_LQ_LH_Conj, S_traj_single_exponent, S_collective_pair, S_AC_exponent]
  refine ⟨by ring, by ring, by ring⟩

theorem eq17_traj_2d_fourier_hst_completion_of_squares
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD   := ( Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (-(1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                 - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
     - (1 / 2) * (uD * aD + utau * atau) =
     -(1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
     -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
  dsimp only
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

def dot3 (N M : ℕ) (X Y : Param3) : ℝ :=
  dot N X.p_w Y.p_w + dot M X.p_pi Y.p_pi + dot M X.p_mu Y.p_mu

def lin_comb_3sec (K_rank : ℕ) (zeta : Vec) (G : ℕ → Param3) : Param3 :=
  { p_w  := fun j => sumN K_rank (fun k => zeta k * (G k).p_w j)
    p_pi := fun j => sumN K_rank (fun k => zeta k * (G k).p_pi j)
    p_mu := fun j => sumN K_rank (fun k => zeta k * (G k).p_mu j) }

theorem dot_lin_comb_swap (D K_rank : ℕ) (u zeta : Vec) (g : ℕ → Vec) :
    dot D u (fun j => sumN K_rank (fun k => zeta k * g k j)) =
    sumN K_rank (fun k => zeta k * dot D u (g k)) := by
  unfold dot
  calc sumN D (fun j => u j * sumN K_rank (fun k => zeta k * g k j))
    _ = sumN D (fun j => sumN K_rank (fun k => zeta k * (u j * g k j))) := by
          apply sumN_ext; intro j _; rw [← sumN_scale_l]; apply sumN_ext; intro k _; ring
    _ = sumN K_rank (fun k => sumN D (fun j => zeta k * (u j * g k j))) := sumN_comm D K_rank _
    _ = sumN K_rank (fun k => zeta k * sumN D (fun j => u j * g k j)) := by
          apply sumN_ext; intro k _; rw [← sumN_scale_l]

theorem eq18_ac_3sector_hst_completion_of_squares
    (N M K_rank : ℕ) (Xhat : Param3) (zeta : Vec) (G_noise : ℕ → Param3) (quad_Sigma_step : ℝ)
    (hfac : sumN K_rank (fun k => (dot3 N M Xhat (G_noise k)) ^ 2) = quad_Sigma_step) :
    ((-(1 / 2) * sumN K_rank (fun k => (zeta k) ^ 2 - (dot3 N M Xhat (G_noise k)) ^ 2))
     + (-(1 / 2) * quad_Sigma_step) =
     -(1 / 2) * sumN K_rank (fun k => (zeta k) ^ 2)) ∧
    (-sumN K_rank (fun k => zeta k * dot3 N M Xhat (G_noise k)) =
     -dot3 N M Xhat (lin_comb_3sec K_rank zeta G_noise)) := by
  constructor
  · rw [← hfac, sumN_minus]; ring
  · unfold dot3 lin_comb_3sec
    dsimp only
    rw [dot_lin_comb_swap N K_rank Xhat.p_w zeta (fun k => (G_noise k).p_w)]
    rw [dot_lin_comb_swap M K_rank Xhat.p_pi zeta (fun k => (G_noise k).p_pi)]
    rw [dot_lin_comb_swap M K_rank Xhat.p_mu zeta (fun k => (G_noise k).p_mu)]
    rw [← sumN_plus, ← sumN_plus]
    congr 1; apply sumN_ext; intro k _; ring

theorem eq19_post_hst_linear_response_phase_grouping
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
    dot3 N M Xhat { p_w  := fun j => Xnext.p_w j - Xn.p_w j
                    p_pi := fun j => Xnext.p_pi j - Xn.p_pi j
                    p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
    - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
    dot3 N M Xhat { p_w  := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j)
                    p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j)
                    p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) } := by
  unfold dot3 dot
  dsimp only
  have hw : sumN N (fun j => Xhat.p_w j * (Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j))) =
      sumN N (fun j => Xhat.p_w j * (Xnext.p_w j - Xn.p_w j)) -
      sumN N (fun j => Xhat.p_w j * Drift.p_w j) -
      sumN N (fun j => Xhat.p_w j * xi_step.p_w j) := by
    rw [← sumN_minus, ← sumN_minus]; apply sumN_ext; intro j _; ring
  have hpi : sumN M (fun j => Xhat.p_pi j * (Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j))) =
      sumN M (fun j => Xhat.p_pi j * (Xnext.p_pi j - Xn.p_pi j)) -
      sumN M (fun j => Xhat.p_pi j * Drift.p_pi j) -
      sumN M (fun j => Xhat.p_pi j * xi_step.p_pi j) := by
    rw [← sumN_minus, ← sumN_minus]; apply sumN_ext; intro j _; ring
  have hmu : sumN M (fun j => Xhat.p_mu j * (Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j))) =
      sumN M (fun j => Xhat.p_mu j * (Xnext.p_mu j - Xn.p_mu j)) -
      sumN M (fun j => Xhat.p_mu j * Drift.p_mu j) -
      sumN M (fun j => Xhat.p_mu j * xi_step.p_mu j) := by
    rw [← sumN_minus, ← sumN_minus]; apply sumN_ext; intro j _; ring
  rw [hw, hpi, hmu]; ring

/-! ## Section 4. Stages 9–10: Action Quadrature, Tilted Wick, Stein, Noise Evolution & Gram Isometry -/

structure StdNormalMoments (Omega : Type*) where
  SN_E  : NormExpectation Omega
  SN_Z  : Omega → ℝ
  SN_m1 : SN_E.E_val SN_Z = 0
  SN_m2 : SN_E.E_val (fun w => (SN_Z w) ^ 2) = 1
  SN_m3 : SN_E.E_val (fun w => (SN_Z w) ^ 3) = 0
  SN_m4 : SN_E.E_val (fun w => (SN_Z w) ^ 4) = 3

theorem eq20_action_exponent_p1_completion_of_squares
    (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0) (hsmu : sig_mu ≠ 0) :
    -(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
    -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2 := by
  field_simp; ring

theorem eq21_action_p1_drift_and_score_identities
    {Omega : Type*} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ) (hsmu : sig_mu ≠ 0) :
    let xi := fun w => -(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = sig_pi * SN.SN_Z w) ∧
    SN.SN_E.E_val (fun _ => 1) = 1 ∧
    SN.SN_E.E_val R_act = 0 ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2 - sig_pi ^ 2) = 0 := by
  dsimp only
  have hR : ∀ w, tau + sig_mu * (-(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w) = sig_pi * SN.SN_Z w := by
    intro w; field_simp; ring
  refine ⟨hR, SN.SN_E.E_const 1, ?_, ?_⟩
  · calc SN.SN_E.E_val (fun w => tau + sig_mu * (-(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w))
      _ = SN.SN_E.E_val (fun w => sig_pi * SN.SN_Z w) := SN.SN_E.E_ext _ _ hR
      _ = sig_pi * SN.SN_E.E_val SN.SN_Z := E_scale SN.SN_E sig_pi SN.SN_Z
      _ = 0 := by rw [SN.SN_m1]; ring
  · calc SN.SN_E.E_val (fun w => (tau + sig_mu * (-(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w)) ^ 2 - sig_pi ^ 2)
      _ = SN.SN_E.E_val (fun w => (sig_pi ^ 2) * (SN.SN_Z w) ^ 2 + (-sig_pi ^ 2) * (1 : ℝ)) := by
            apply SN.SN_E.E_ext; intro w; rw [hR w]; ring
      _ = (sig_pi ^ 2) * SN.SN_E.E_val (fun w => (SN.SN_Z w) ^ 2) + (-sig_pi ^ 2) * SN.SN_E.E_val (fun _ => 1) :=
            SN.SN_E.E_lin _ _ _ _
      _ = 0 := by rw [SN.SN_m2, SN.SN_E.E_const]; ring

theorem eq22_action_exponent_p2_completion_of_squares
    (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
     -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
     (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25) := by
  dsimp only
  refine ⟨by field_simp; ring, by norm_num⟩

theorem eq23_action_p2_polynomial_moments_exact
    {Omega : Type*} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ)
    (hspi : 0 < sig_pi) (hh : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let xi := fun w => -(2 * sig_mu / h) * tau + (sig_pi / Real.sqrt h) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = -(sig_pi ^ 2 / h) * tau + (sig_mu * sig_pi / Real.sqrt h) * SN.SN_Z w) ∧
    SN.SN_E.E_val R_act = -(sig_pi ^ 2 / h) * tau ∧
    SN.SN_E.E_val (fun w => R_act w / sig_pi ^ 2) = -(tau / h) ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2) =
      (sig_pi ^ 4 / h ^ 2) * tau ^ 2 + (sig_mu ^ 2 * sig_pi ^ 2) / h ∧
    SN.SN_E.E_val (fun w => (R_act w / sig_pi ^ 2) ^ 2) =
      tau ^ 2 / h ^ 2 + sig_mu ^ 2 / (sig_pi ^ 2 * h) := by
  dsimp only
  have hh_ne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hh
  have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
  have hsh_pos : 0 < Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) := Real.sqrt_pos.mpr hh
  have hsh_ne : Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) ≠ 0 := ne_of_gt hsh_pos
  have hsh_sq : Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 = 2 * sig_mu ^ 2 - sig_pi ^ 2 := Real.sq_sqrt (le_of_lt hh)
  have hR : ∀ w, tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w) =
      -(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_mu * sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w := by
    intro w; field_simp; ring
  have hER : SN.SN_E.E_val (fun w => tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) =
      -(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau := by
    calc SN.SN_E.E_val (fun w => tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w))
      _ = SN.SN_E.E_val (fun w => (-(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) * (1 : ℝ) + (sig_mu * sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w) := by
            apply SN.SN_E.E_ext; intro w; rw [hR w]; ring
      _ = (-(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) * SN.SN_E.E_val (fun _ => 1) + (sig_mu * sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_E.E_val SN.SN_Z :=
            SN.SN_E.E_lin _ _ _ _
      _ = -(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau := by rw [SN.SN_E.E_const, SN.SN_m1]; ring
  have hER_div : SN.SN_E.E_val (fun w => (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) / sig_pi ^ 2) =
      -(tau / (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by
    calc SN.SN_E.E_val (fun w => (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) / sig_pi ^ 2)
      _ = SN.SN_E.E_val (fun w => (sig_pi ^ 2)⁻¹ * (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w))) := by
            apply SN.SN_E.E_ext; intro w; ring
      _ = (sig_pi ^ 2)⁻¹ * SN.SN_E.E_val (fun w => tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) :=
            E_scale SN.SN_E _ _
      _ = -(tau / (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by rw [hER]; field_simp; ring
  have hER2 : SN.SN_E.E_val (fun w => (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) ^ 2) =
      (sig_pi ^ 4 / (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2) * tau ^ 2 + (sig_mu ^ 2 * sig_pi ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
    let a := -(sig_pi ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau
    let b := sig_mu * sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)
    calc SN.SN_E.E_val (fun w => (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) ^ 2)
      _ = SN.SN_E.E_val (fun w => (a ^ 2) * (1 : ℝ) + 1 * ((2 * a * b) * SN.SN_Z w + (b ^ 2) * (SN.SN_Z w) ^ 2)) := by
            apply SN.SN_E.E_ext; intro w; rw [hR w]; dsimp [a, b]; ring
      _ = (a ^ 2) * SN.SN_E.E_val (fun _ => 1) + 1 * ((2 * a * b) * SN.SN_E.E_val SN.SN_Z + (b ^ 2) * SN.SN_E.E_val (fun w => (SN.SN_Z w) ^ 2)) := by
            rw [SN.SN_E.E_lin, SN.SN_E.E_lin]
      _ = a ^ 2 + b ^ 2 := by rw [SN.SN_E.E_const, SN.SN_m1, SN.SN_m2]; ring
      _ = (sig_pi ^ 4 / (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2) * tau ^ 2 + (sig_mu ^ 2 * sig_pi ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
            have ha2 : a ^ 2 = (sig_pi ^ 4 / (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2) * tau ^ 2 := by
              dsimp [a]; field_simp; ring
            have hb2 : b ^ 2 = (sig_mu ^ 2 * sig_pi ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
              dsimp [b]
              calc (sig_mu * sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) ^ 2
                _ = (sig_mu ^ 2 * sig_pi ^ 2) / (Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2) := by ring
                _ = (sig_mu ^ 2 * sig_pi ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by rw [hsh_sq]
            rw [ha2, hb2]
  have hER2_div : SN.SN_E.E_val (fun w => ((tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) / sig_pi ^ 2) ^ 2) =
      tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 + sig_mu ^ 2 / (sig_pi ^ 2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by
    calc SN.SN_E.E_val (fun w => ((tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) / sig_pi ^ 2) ^ 2)
      _ = SN.SN_E.E_val (fun w => (sig_pi ^ 4)⁻¹ * (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) ^ 2) := by
            apply SN.SN_E.E_ext; intro w; ring
      _ = (sig_pi ^ 4)⁻¹ * SN.SN_E.E_val (fun w => (tau + sig_mu * (-(2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau + (sig_pi / Real.sqrt (2 * sig_mu ^ 2 - sig_pi ^ 2)) * SN.SN_Z w)) ^ 2) :=
            E_scale SN.SN_E _ _
      _ = tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 + sig_mu ^ 2 / (sig_pi ^ 2 * (2 * sig_mu ^ 2 - sig_pi ^ 2)) := by rw [hER2]; field_simp; ring
  exact ⟨hR, hER, hER_div, hER2, hER2_div⟩

theorem eq24_tilted_2d_gaussian_completion_of_squares
    (Cdd Cdt Ctt mD mtau h Delta tau : ℝ)
    (hdet : Cdd * Ctt - Cdt ^ 2 ≠ 0) (hh : h ≠ 0) (hden : h - 2 * Ctt ≠ 0) :
    let detC := Cdd * Ctt - Cdt ^ 2
    let denom := h - 2 * Ctt
    let Ctt_til  := (h * Ctt) / denom
    let Cdt_til  := (h * Cdt) / denom
    let Cdd_til  := Cdd + (2 * Cdt ^ 2) / denom
    let detC_til := Cdd_til * Ctt_til - Cdt_til ^ 2
    let mtau_til := (h / denom) * mtau
    let mD_til   := mD + (2 * Cdt / denom) * mtau
    let uD := Delta - mD
    let ut := tau - mtau
    let uD_til := Delta - mD_til
    let ut_til := tau - mtau_til
    detC_til = (h / denom) * detC ∧
    (-(1 / (2 * detC)) * (Ctt * uD ^ 2 - 2 * Cdt * uD * ut + Cdd * ut ^ 2) + tau ^ 2 / h =
     -(1 / (2 * detC_til)) * (Ctt_til * uD_til ^ 2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til ^ 2)
     + mtau ^ 2 / denom) := by
  dsimp only
  have hdet_til : (Cdd + 2 * Cdt ^ 2 / (h - 2 * Ctt)) * (h * Ctt / (h - 2 * Ctt)) -
      (h * Cdt / (h - 2 * Ctt)) ^ 2 = h / (h - 2 * Ctt) * (Cdd * Ctt - Cdt ^ 2) := by
    field_simp; ring
  refine ⟨hdet_til, ?_⟩
  rw [hdet_til]
  field_simp
  ring

structure BiStdNormal (Omega : Type*) where
  BSN_E  : NormExpectation Omega
  BSN_Z1 : Omega → ℝ
  BSN_Z2 : Omega → ℝ
  BSN_10 : BSN_E.E_val BSN_Z1 = 0
  BSN_01 : BSN_E.E_val BSN_Z2 = 0
  BSN_20 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 2) = 1
  BSN_11 : BSN_E.E_val (fun w => BSN_Z1 w * BSN_Z2 w) = 0
  BSN_02 : BSN_E.E_val (fun w => (BSN_Z2 w) ^ 2) = 1
  BSN_30 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 3) = 0
  BSN_21 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 2 * BSN_Z2 w) = 0
  BSN_12 : BSN_E.E_val (fun w => BSN_Z1 w * (BSN_Z2 w) ^ 2) = 0
  BSN_03 : BSN_E.E_val (fun w => (BSN_Z2 w) ^ 3) = 0
  BSN_40 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 4) = 3
  BSN_31 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 3 * BSN_Z2 w) = 0
  BSN_22 : BSN_E.E_val (fun w => (BSN_Z1 w) ^ 2 * (BSN_Z2 w) ^ 2) = 1
  BSN_13 : BSN_E.E_val (fun w => BSN_Z1 w * (BSN_Z2 w) ^ 3) = 0

theorem eq25_wick_2d_gaussian_moments_1_to_4
    {Omega : Type*} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ) :
    let E := B2.BSN_E
    let Z1 := B2.BSN_Z1
    let Z2 := B2.BSN_Z2
    let tau   := fun w => mtau + s_t * Z1 w
    let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w
    let v_tau := s_t ^ 2
    let c_Dt  := a_d * s_t
    let v_D   := a_d ^ 2 + b_d ^ 2
    E.E_val Delta = mD ∧
    E.E_val tau = mtau ∧
    E.E_val (fun w => Delta w * tau w) = mD * mtau + c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D ∧
    E.E_val (fun w => (Delta w) ^ 2 * tau w) = (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
      (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2 := by
  dsimp only
  have h1 : B2.BSN_E.E_val (fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) = mD := by
    have heq : (fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) =
        (fun w => mD + (a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w)) := by ext w; ring
    rw [heq, E_add, B2.BSN_E.E_const, E_add, E_scale, E_scale, B2.BSN_10, B2.BSN_01]; ring
  have h2 : B2.BSN_E.E_val (fun w => mtau + s_t * B2.BSN_Z1 w) = mtau := by
    rw [E_add, B2.BSN_E.E_const, E_scale, B2.BSN_10]; ring
  have h3 : B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) * (mtau + s_t * B2.BSN_Z1 w)) =
      mD * mtau + a_d * s_t := by
    have heq : (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) * (mtau + s_t * B2.BSN_Z1 w)) =
        (fun w => (mD * mtau) + ((mD * s_t + mtau * a_d) * B2.BSN_Z1 w +
          ((mtau * b_d) * B2.BSN_Z2 w + ((a_d * s_t) * (B2.BSN_Z1 w) ^ 2 + (b_d * s_t) * (B2.BSN_Z1 w * B2.BSN_Z2 w))))) := by
      ext w; ring
    rw [heq, E_add, B2.BSN_E.E_const, E_add, E_add, E_add, E_scale, E_scale, E_scale, E_scale]
    rw [B2.BSN_10, B2.BSN_01, B2.BSN_20, B2.BSN_11]; ring
  have h4 : B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2) =
      mD ^ 2 + (a_d ^ 2 + b_d ^ 2) := by
    have heq : (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2) =
        (fun w => mD ^ 2 + ((2 * mD * a_d) * B2.BSN_Z1 w +
          ((2 * mD * b_d) * B2.BSN_Z2 w + ((a_d ^ 2) * (B2.BSN_Z1 w) ^ 2 +
            ((2 * a_d * b_d) * (B2.BSN_Z1 w * B2.BSN_Z2 w) + (b_d ^ 2) * (B2.BSN_Z2 w) ^ 2))))) := by
      ext w; ring
    rw [heq, E_add, B2.BSN_E.E_const, E_add, E_add, E_add, E_add, E_scale, E_scale, E_scale, E_scale, E_scale]
    rw [B2.BSN_10, B2.BSN_01, B2.BSN_20, B2.BSN_11, B2.BSN_02]; ring
  have h5 : B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w)) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t) := by
    have heq : (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w)) =
        (fun w => (mD ^ 2 * mtau) +
          ((mD ^ 2 * s_t + 2 * mD * a_d * mtau) * B2.BSN_Z1 w +
          ((2 * mD * b_d * mtau) * B2.BSN_Z2 w +
          ((2 * mD * a_d * s_t + a_d ^ 2 * mtau) * (B2.BSN_Z1 w) ^ 2 +
          ((2 * mD * b_d * s_t + 2 * a_d * b_d * mtau) * (B2.BSN_Z1 w * B2.BSN_Z2 w) +
          ((b_d ^ 2 * mtau) * (B2.BSN_Z2 w) ^ 2 +
          ((a_d ^ 2 * s_t) * (B2.BSN_Z1 w) ^ 3 +
          ((2 * a_d * b_d * s_t) * ((B2.BSN_Z1 w) ^ 2 * B2.BSN_Z2 w) +
           (b_d ^ 2 * s_t) * (B2.BSN_Z1 w * (B2.BSN_Z2 w) ^ 2))))))))) := by
      ext w; ring
    rw [heq, E_add, B2.BSN_E.E_const]
    simp only [E_add, E_scale]
    rw [B2.BSN_10, B2.BSN_01, B2.BSN_20, B2.BSN_11, B2.BSN_02, B2.BSN_30, B2.BSN_21, B2.BSN_12]; ring
  have h6 : B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2 := by
    have heq : (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
        (fun w => (mD ^ 2 * mtau ^ 2) +
          ((2 * mD ^ 2 * mtau * s_t + 2 * mD * a_d * mtau ^ 2) * B2.BSN_Z1 w +
          ((2 * mD * b_d * mtau ^ 2) * B2.BSN_Z2 w +
          ((mD ^ 2 * s_t ^ 2 + 4 * mD * a_d * mtau * s_t + a_d ^ 2 * mtau ^ 2) * (B2.BSN_Z1 w) ^ 2 +
          ((4 * mD * b_d * mtau * s_t + 2 * a_d * b_d * mtau ^ 2) * (B2.BSN_Z1 w * B2.BSN_Z2 w) +
          ((b_d ^ 2 * mtau ^ 2) * (B2.BSN_Z2 w) ^ 2 +
          ((2 * mD * a_d * s_t ^ 2 + 2 * a_d ^ 2 * mtau * s_t) * (B2.BSN_Z1 w) ^ 3 +
          ((2 * mD * b_d * s_t ^ 2 + 4 * a_d * b_d * mtau * s_t) * ((B2.BSN_Z1 w) ^ 2 * B2.BSN_Z2 w) +
          ((2 * b_d ^ 2 * mtau * s_t) * (B2.BSN_Z1 w * (B2.BSN_Z2 w) ^ 2) +
          ((a_d ^ 2 * s_t ^ 2) * (B2.BSN_Z1 w) ^ 4 +
          ((2 * a_d * b_d * s_t ^ 2) * ((B2.BSN_Z1 w) ^ 3 * B2.BSN_Z2 w) +
           (b_d ^ 2 * s_t ^ 2) * ((B2.BSN_Z1 w) ^ 2 * (B2.BSN_Z2 w) ^ 2)))))))))))) := by
      ext w; ring
    rw [heq, E_add, B2.BSN_E.E_const]
    simp only [E_add, E_scale]
    rw [B2.BSN_10, B2.BSN_01, B2.BSN_20, B2.BSN_11, B2.BSN_02,
        B2.BSN_30, B2.BSN_21, B2.BSN_12, B2.BSN_40, B2.BSN_31, B2.BSN_22]; ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def mat_add (A B_m : Mat) : Mat := fun i j => A i j + B_m i j
def mat_sub (A B_m : Mat) : Mat := fun i j => A i j - B_m i j
def mat_scale (c : ℝ) (A : Mat) : Mat := fun i j => c * A i j
def mat_trans (A : Mat) : Mat := fun i j => A j i
def mat_id : Mat := kronecker_nat
def mat_outer (u v : Vec) : Mat := fun i j => u i * v j
def mat_mul (D : ℕ) (A B_m : Mat) : Mat := fun i k => sumN D (fun j => A i j * B_m j k)

theorem mat_mul_id_l (D : ℕ) (A : Mat) (i k : ℕ) (hi : i < D) :
    mat_mul D mat_id A i k = A i k := by
  unfold mat_mul mat_id kronecker_nat
  induction D with
  | zero => omega
  | succ m ihm =>
    simp only [sumN]
    by_cases him : i = m
    · subst him
      have hz : sumN i (fun j => (if i = j then 1 else 0) * A j k) = 0 := by
        calc sumN i (fun j => (if i = j then 1 else 0) * A j k)
          _ = sumN i (fun _ => 0) := by
                apply sumN_ext; intro j hj
                have hne : i ≠ j := by omega
                simp [hne]
          _ = 0 := sumN_zero i
      rw [hz]; simp
    · have hi' : i < m := by omega
      rw [ihm hi']
      simp [him]

theorem mat_mul_id_r (D : ℕ) (A : Mat) (i k : ℕ) (hk : k < D) :
    mat_mul D A mat_id i k = A i k := by
  unfold mat_mul mat_id kronecker_nat
  induction D with
  | zero => omega
  | succ m ihm =>
    simp only [sumN]
    by_cases hmk : m = k
    · subst hmk
      have hz : sumN m (fun j => A i j * (if j = m then 1 else 0)) = 0 := by
        calc sumN m (fun j => A i j * (if j = m then 1 else 0))
          _ = sumN m (fun _ => 0) := by
                apply sumN_ext; intro j hj
                have hne : j ≠ m := by omega
                simp [hne]
          _ = 0 := sumN_zero m
      rw [hz]; simp
    · have hk' : k < m := by omega
      rw [ihm hk']
      simp [hmk]

theorem mat_mul_add_l (D : ℕ) (A1 A2 B_m : Mat) (i k : ℕ) :
    mat_mul D (mat_add A1 A2) B_m i k = mat_mul D A1 B_m i k + mat_mul D A2 B_m i k := by
  unfold mat_mul mat_add; rw [← sumN_plus]; apply sumN_ext; intro _ _; ring

theorem mat_mul_add_r (D : ℕ) (A B1 B2 : Mat) (i k : ℕ) :
    mat_mul D A (mat_add B1 B2) i k = mat_mul D A B1 i k + mat_mul D A B2 i k := by
  unfold mat_mul mat_add; rw [← sumN_plus]; apply sumN_ext; intro _ _; ring

theorem mat_mul_assoc_sum (D2 D3 : ℕ) (A B_m C_m : Mat) (i l : ℕ) :
    sumN D2 (fun j => A i j * sumN D3 (fun k => B_m j k * C_m k l)) =
    sumN D3 (fun k => sumN D2 (fun j => A i j * B_m j k) * C_m k l) := by
  calc sumN D2 (fun j => A i j * sumN D3 (fun k => B_m j k * C_m k l))
    _ = sumN D2 (fun j => sumN D3 (fun k => A i j * B_m j k * C_m k l)) := by
          apply sumN_ext; intro j _; rw [← sumN_scale_l]; apply sumN_ext; intro k _; ring
    _ = sumN D3 (fun k => sumN D2 (fun j => A i j * B_m j k * C_m k l)) := sumN_comm D2 D3 _
    _ = sumN D3 (fun k => sumN D2 (fun j => A i j * B_m j k) * C_m k l) := by
          apply sumN_ext; intro k _; rw [← sumN_scale_r]

theorem eq28_stein_cross_covariance_matrix_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (D K_dim : ℕ) (L_fac : Mat) (Z_vec : ℕ → Omega → ℝ)
    (h_vec : ℕ → Omega → ℝ) (dh_dX : ℕ → ℕ → Omega → ℝ) (i j : ℕ)
    (hstein : ∀ k, k < K_dim →
      E.E_val (fun w => Z_vec k w * h_vec j w) =
      E.E_val (fun w => sumN D (fun m => dh_dX j m w * L_fac m k))) :
    let dX := fun idx w => sumN K_dim (fun k => L_fac idx k * Z_vec k w)
    let P_mat := mat_mul_gram D K_dim L_fac
    let A_mat := fun r m => E.E_val (dh_dX r m)
    E.E_val (fun w => dX i w * h_vec j w) = mat_mul D P_mat (mat_trans A_mat) i j := by
  dsimp only
  have hsum_E : ∀ n (F : ℕ → Omega → ℝ),
      E.E_val (fun w => sumN n (fun r => F r w)) = sumN n (fun r => E.E_val (F r)) := by
    intro n
    induction n with
    | zero => intro F; exact E.E_const 0
    | succ r ihr => intro F; simp only [sumN]; rw [E_add, ihr]
  calc E.E_val (fun w => sumN K_dim (fun k => L_fac i k * Z_vec k w) * h_vec j w)
    _ = E.E_val (fun w => sumN K_dim (fun k => L_fac i k * (Z_vec k w * h_vec j w))) := by
          apply E.E_ext; intro w; rw [← sumN_scale_r]; apply sumN_ext; intro k _; ring
    _ = sumN K_dim (fun k => E.E_val (fun w => L_fac i k * (Z_vec k w * h_vec j w))) := hsum_E K_dim _
    _ = sumN K_dim (fun k => L_fac i k * sumN D (fun m => L_fac m k * E.E_val (dh_dX j m))) := by
          apply sumN_ext; intro k hk
          rw [E_scale, hstein k hk, hsum_E]
          congr 1; apply sumN_ext; intro m _
          have hm : (fun w => dh_dX j m w * L_fac m k) = (fun w => L_fac m k * dh_dX j m w) := by ext w; ring
          rw [hm, E_scale]
    _ = mat_mul D (mat_mul_gram D K_dim L_fac) (mat_trans (fun r m => E.E_val (dh_dX r m))) i j := by
          rw [mat_mul_assoc_sum K_dim D (fun _ k => L_fac i k) (fun k m => L_fac m k)
                (fun m _ => E.E_val (dh_dX j m)) 0 0]
          rfl

theorem sumN_diag_offdiag (B : ℕ) (d_val o_val : ℝ) :
    sumN B (fun b1 => sumN B (fun b2 => if b1 = b2 then d_val else o_val)) =
    (B : ℝ) * d_val + (B : ℝ) * ((B : ℝ) - 1) * o_val := by
  induction B with
  | zero => simp [sumN]
  | succ m ihm =>
    simp only [sumN]
    have hlast : sumN m (fun b2 => if m = b2 then d_val else o_val) = (m : ℝ) * o_val := by
      calc sumN m (fun b2 => if m = b2 then d_val else o_val)
        _ = sumN m (fun _ => o_val) := by
              apply sumN_ext; intro b2 hb2; have hne : m ≠ b2 := ne_of_gt hb2; simp [hne]
        _ = (m : ℝ) * o_val := sumN_const m o_val
    have hprev : sumN m (fun b1 => sumN m (fun b2 => if b1 = b2 then d_val else o_val) +
                        (if b1 = m then d_val else o_val)) =
        sumN m (fun b1 => sumN m (fun b2 => if b1 = b2 then d_val else o_val)) + (m : ℝ) * o_val := by
      rw [sumN_plus]
      congr 1
      calc sumN m (fun b1 => if b1 = m then d_val else o_val)
        _ = sumN m (fun _ => o_val) := by
              apply sumN_ext; intro b1 hb1; have hne : b1 ≠ m := ne_of_lt hb1; simp [hne]
        _ = (m : ℝ) * o_val := sumN_const m o_val
    rw [hprev, ihm, hlast]
    simp only [↓reduceIte]
    push_cast
    ring

theorem eq29_batch_step_covariance_exact_decomposition
    (B : ℕ) (Q1_ij bbar_i bbar_j Cov_m_ij : ℝ) (hB : 0 < B) :
    let B_r := (B : ℝ)
    (B_r ^ 2)⁻¹ * sumN B (fun b1 => sumN B (fun b2 =>
      if b1 = b2 then (Q1_ij - bbar_i * bbar_j) else Cov_m_ij)) =
    (1 / B_r) * (Q1_ij - bbar_i * bbar_j) + ((B_r - 1) / B_r) * Cov_m_ij := by
  dsimp only
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  rw [sumN_diag_offdiag]
  field_simp
  ring

theorem eq30_macroscopic_noise_covariance_evolution_equivalence
    (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → P r s = P s r) :
    let B_r   := (B : ℝ)
    let R_mat := mat_mul D P (mat_trans A)
    let APA   := mat_mul D (mat_mul D A P) (mat_trans A)
    let bbT   := mat_outer bbar bbar
    let I_p_A := mat_add mat_id A
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
    (P i k + R_mat i k + mat_trans R_mat i k
     + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (B = 1 →
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
     P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k) := by
  dsimp only
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have htr_add : mat_trans (mat_add mat_id A) = mat_add mat_id (mat_trans A) := by
    ext r s
    unfold mat_trans mat_add mat_id kronecker_nat
    by_cases hrs : r = s
    · subst hrs; simp
    · have hsr : s ≠ r := Ne.symm hrs
      simp [hrs, hsr]
  have hRtr : mat_trans (mat_mul D P (mat_trans A)) i k = mat_mul D A P i k := by
    unfold mat_trans mat_mul
    apply sumN_ext; intro j hj
    rw [hsym k j hk hj]; ring
  have hprop :
      mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_trans (mat_mul D P (mat_trans A)) i k +
      mat_mul D (mat_mul D A P) (mat_trans A) i k := by
    rw [htr_add, mat_mul_add_r, mat_mul_id_r D _ i k hk, mat_mul_add_l, mat_mul_id_l D P i k hi]
    have hright :
        mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans A) i k =
        mat_mul D P (mat_trans A) i k + mat_mul D (mat_mul D A P) (mat_trans A) i k := by
      unfold mat_mul at *
      calc sumN D (fun j => sumN D (fun m => mat_add mat_id A i m * P m j) * mat_trans A j k)
        _ = sumN D (fun j => (mat_mul D mat_id P i j + mat_mul D A P i j) * mat_trans A j k) := by
              apply sumN_ext; intro j _; rw [← mat_mul_add_l]; rfl
        _ = sumN D (fun j => P i j * mat_trans A j k) + sumN D (fun j => mat_mul D A P i j * mat_trans A j k) := by
              rw [← sumN_plus]; apply sumN_ext; intro j _; rw [mat_mul_id_l D P i j hi]; ring
    rw [hright, hRtr]; ring
  constructor
  · rw [hprop]; field_simp; ring
  · intro hB1; subst hB1; rw [hprop, hRtr]; norm_num; ring

def gram_from_Phi (N : ℕ) (inv_N : ℝ) (Phi : Mat) : Mat :=
  fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j)

def frob_inner (D : ℕ) (A B_m : Mat) : ℝ :=
  sumN D (fun i => sumN D (fun j => A i j * B_m i j))

def span_cov (S_cnt _N : ℕ) (inv_N : ℝ) (Phi M_s : Mat) : Mat :=
  fun j1 j2 => inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M_s s1 s2 * Phi s2 j2))

/-! ## Section 5. Stage 11: Two-Phase Split, Markov Bridge, Nonlinear Batch-B & Kesten Trace -/

theorem eq33_two_phase_disjoint_event_moment_subtraction
    {Omega : Type*} (E : NormExpectation Omega) (ind_zero Y_i Y_j : Omega → ℝ) :
    let ind_hit := fun w => 1 - ind_zero w
    (E.E_val (fun w => ind_hit w * Y_i w) = E.E_val Y_i - E.E_val (fun w => ind_zero w * Y_i w)) ∧
    (E.E_val (fun w => ind_hit w * (Y_i w * Y_j w)) =
     E.E_val (fun w => Y_i w * Y_j w) - E.E_val (fun w => ind_zero w * (Y_i w * Y_j w))) ∧
    ((∀ w, ind_zero w * Y_i w = 0) →
     E.E_val (fun w => ind_hit w * Y_i w) = E.E_val Y_i ∧
     E.E_val (fun w => ind_hit w * (Y_i w * Y_j w)) = E.E_val (fun w => Y_i w * Y_j w)) := by
  dsimp only
  have h1 : E.E_val (fun w => (1 - ind_zero w) * Y_i w) = E.E_val Y_i - E.E_val (fun w => ind_zero w * Y_i w) := by
    calc E.E_val (fun w => (1 - ind_zero w) * Y_i w)
      _ = E.E_val (fun w => 1 * Y_i w + (-1) * (ind_zero w * Y_i w)) := E.E_ext _ _ (fun w => by ring)
      _ = 1 * E.E_val Y_i + (-1) * E.E_val (fun w => ind_zero w * Y_i w) := E.E_lin _ _ _ _
      _ = E.E_val Y_i - E.E_val (fun w => ind_zero w * Y_i w) := by ring
  have h2 : E.E_val (fun w => (1 - ind_zero w) * (Y_i w * Y_j w)) =
      E.E_val (fun w => Y_i w * Y_j w) - E.E_val (fun w => ind_zero w * (Y_i w * Y_j w)) := by
    calc E.E_val (fun w => (1 - ind_zero w) * (Y_i w * Y_j w))
      _ = E.E_val (fun w => 1 * (Y_i w * Y_j w) + (-1) * (ind_zero w * (Y_i w * Y_j w))) := E.E_ext _ _ (fun w => by ring)
      _ = 1 * E.E_val (fun w => Y_i w * Y_j w) + (-1) * E.E_val (fun w => ind_zero w * (Y_i w * Y_j w)) := E.E_lin _ _ _ _
      _ = E.E_val (fun w => Y_i w * Y_j w) - E.E_val (fun w => ind_zero w * (Y_i w * Y_j w)) := by ring
  refine ⟨h1, h2, ?_⟩
  intro hvan
  have hz1 : E.E_val (fun w => ind_zero w * Y_i w) = 0 := by
    rw [E.E_ext _ (fun _ => 0) hvan, E.E_const]
  have hz2 : E.E_val (fun w => ind_zero w * (Y_i w * Y_j w)) = 0 := by
    rw [E.E_ext _ (fun _ => 0) (fun w => by calc ind_zero w * (Y_i w * Y_j w) = (ind_zero w * Y_i w) * Y_j w := by ring
                                              _ = 0 := by rw [hvan w]; ring), E.E_const]
  rw [h1, h2, hz1, hz2]; constructor <;> ring

theorem eq34_two_phase_state_conditional_total_covariance
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (i k : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
    let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + mu0 s i * mu0 s k) +
      p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
      p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))) := by
  dsimp only
  let ci := sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i)
  let ck := sumN S_cnt (fun s => p0 s * mu0 s k + p1 s * mu1 s k)
  have h_rhs :
      sumN S_cnt (fun s =>
        p0 s * (W0 s i k + (mu0 s i - ci) * (mu0 s k - ck)) +
        p1 s * (W1 s i k + (mu1 s i - ci) * (mu1 s k - ck))) =
      sumN S_cnt (fun s =>
        (p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
        ck * (p0 s * mu0 s i + p1 s * mu1 s i) -
        ci * (p0 s * mu0 s k + p1 s * mu1 s k) +
        (ci * ck) * (p0 s + p1 s)) := by
    apply sumN_ext; intro s _; ring
  have h_sum1 : sumN S_cnt (fun s =>
        (p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
        ck * (p0 s * mu0 s i + p1 s * mu1 s i) -
        ci * (p0 s * mu0 s k + p1 s * mu1 s k) +
        (ci * ck) * (p0 s + p1 s)) =
      sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
      ck * ci - ci * ck + (ci * ck) * sumN S_cnt (fun s => p0 s + p1 s) := by
    rw [sumN_plus, sumN_minus, sumN_minus, sumN_scale_l, sumN_scale_l, sumN_scale_l]
  rw [h_rhs, h_sum1, hmass]
  change sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - ci * ck =
    sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
    ck * ci - ci * ck + (ci * ck) * 1
  ring

theorem eq35_two_phase_absorbing_zero_norm_and_iid_split
    (S_cnt : ℕ) (p0_vec p1_vec nu1_vec : Vec)
    (p0_iid : ℝ) (cbar1 : Vec) (Vc1 : Mat) (i k : ℕ) :
    let p1_iid := 1 - p0_iid
    let cbar   := fun r => p1_iid * cbar1 r
    let Vc     := fun r c => p1_iid * Vc1 r c + p0_iid * p1_iid * cbar1 r * cbar1 c
    (sumN S_cnt (fun s => p0_vec s * 0 + p1_vec s * nu1_vec s) =
     sumN S_cnt (fun s => p1_vec s * nu1_vec s)) ∧
    (p1_iid * (Vc1 i k + cbar1 i * cbar1 k) - cbar i * cbar k = Vc i k) := by
  dsimp only
  refine ⟨sumN_ext _ _ _ (fun _ _ => by ring), by ring⟩

theorem eq36_nonlinear_batch_B_total_covariance_law
    (D B : ℕ) (Vc R_cb Q1_bar Eb1b1T Sigma_bb A_lin : Mat) (bbar : Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsym : ∀ r s, r < D → s < D → Vc r s = Vc s r)
    (hsig : Sigma_bb i k = Eb1b1T i k - mat_outer bbar bbar i k) :
    let B_r := (B : ℝ)
    let bbT := mat_outer bbar bbar
    ((1 / B_r) * (Q1_bar i k - Eb1b1T i k) + Sigma_bb i k =
     (1 / B_r) * (Q1_bar i k - bbT i k) + ((B_r - 1) / B_r) * Sigma_bb i k) ∧
    (R_cb i k = mat_mul D Vc (mat_trans A_lin) i k →
     mat_trans R_cb i k = mat_trans (mat_mul D Vc (mat_trans A_lin)) i k →
     Sigma_bb i k = mat_mul D (mat_mul D A_lin Vc) (mat_trans A_lin) i k →
     let I_p_A := mat_add mat_id A_lin
     let APA   := mat_mul D (mat_mul D A_lin Vc) (mat_trans A_lin)
     let D_eff := fun r s => (1 / B_r) * (Q1_bar r s - bbT r s - APA r s)
     Vc i k + R_cb i k + mat_trans R_cb i k
     + (1 / B_r) * (Q1_bar i k - bbT i k) + ((B_r - 1) / B_r) * Sigma_bb i k =
     mat_mul D (mat_mul D I_p_A Vc) (mat_trans I_p_A) i k + D_eff i k) := by
  dsimp only
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hB)
  constructor
  · rw [hsig]; field_simp; ring
  · intro hR1 hR2 hS2
    rw [hR1, hR2, hS2]
    exact (eq30_macroscopic_noise_covariance_evolution_equivalence D B Vc A_lin Q1_bar bbar i k hB hi hk hsym).1

def acc_prefix : ℕ → (ℕ → Vec) → ℕ → ℝ
  | 0, _, _ => 0
  | m + 1, h_step, i => acc_prefix m h_step i + h_step m i

theorem acc_quadratic_telescope (B : ℕ) (h_step : ℕ → Vec) (i j : ℕ) :
    acc_prefix B h_step i * acc_prefix B h_step j =
    sumN B (fun k =>
      acc_prefix k h_step i * h_step k j +
      h_step k i * acc_prefix k h_step j +
      h_step k i * h_step k j) := by
  induction B with
  | zero => simp [acc_prefix, sumN]
  | succ m ihm => simp only [acc_prefix, sumN, ← ihm]; ring

theorem eq37_markov_intra_batch_forward_backward_bridge_identity
    (B : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i j : ℕ) :
    let C_B := acc_prefix B h_step
    (c_start i + C_B i) * (c_start j + C_B j) =
    c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
    sumN B (fun k =>
      acc_prefix k h_step i * h_step k j +
      h_step k i * acc_prefix k h_step j +
      h_step k i * h_step k j) := by
  dsimp only
  rw [← acc_quadratic_telescope]
  ring

theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2
    (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : ℝ) :
    let F_next := i_t + gamma * rho * F
    let c_next_i := c_i + u_i + v_i * F
    let c_next_j := c_j + u_j + v_j * F
    (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (c_next_i * F_next =
     (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * F ^ 2) ∧
    (c_next_i * c_next_j =
     (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * F ^ 2) ∧
    (let g_canon : ℝ := 199 / 200
     let sp_canon : ℝ := 4 / 5
     let h_canon : ℝ := 34 / 25
     let base_l2 : ℝ := g_canon ^ 2 / (sp_canon * Real.sqrt h_canon)
     1 < base_l2 ∧ 1 < base_l2 * Real.exp (tau ^ 2 / h_canon)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, ?_⟩
  have hsh_pos : 0 < Real.sqrt (34 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hd_pos : 0 < (4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) := by positivity
  have hd_sq : ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) ^ 2 = (16 / 25) * (34 / 25) := by
    calc ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) ^ 2
      _ = (16 / 25 : ℝ) * (Real.sqrt (34 / 25 : ℝ) ^ 2) := by ring
      _ = (16 / 25) * (34 / 25) := by rw [Real.sq_sqrt (by norm_num)]
  have hcmp_sq : ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) ^ 2 < ((199 / 200 : ℝ) ^ 2) ^ 2 := by
    rw [hd_sq]; norm_num
  have hd_lt : (4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ) < (199 / 200 : ℝ) ^ 2 := by
    nlinarith [hcmp_sq, hd_pos]
  have hbase : 1 < (199 / 200 : ℝ) ^ 2 / ((4 / 5 : ℝ) * Real.sqrt (34 / 25 : ℝ)) := by
    rw [lt_div_iff₀ hd_pos]
    linarith
  have hexp : 1 ≤ Real.exp (tau ^ 2 / (34 / 25 : ℝ)) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    positivity
  exact ⟨hbase, by nlinarith [hbase, hexp]⟩

/-! ## Section 6. Multi-Sector (`Param4`/`Param5`), Behavior-B Bounded Mixture (`<= 4/3`),
       Dynamic Mixture Markov Kernels, and NGQ Quantile Quenched Operators -/

theorem eq38_learned_4sector_coupled_second_moment_expansion
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    let eps_f := (i_sp - f_sp) + gamma * rho * f_s
    let h_w   := eta_w * kc_v * rho * delta
    let h_pi  := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act
    let h_eta := eta_f * eps_f
    (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
    (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
    (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) *
                    (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  field_simp
  ring

@[ext]
structure Param4 where
  p4_w   : Vec
  p4_pi  : Vec
  p4_mu  : Vec
  p4_aux : Vec

@[ext]
structure Param5 where
  p5_w   : Vec
  p5_pi  : Vec
  p5_mu  : Vec
  p5_y   : Vec
  p5_eta : Vec

def dot4 (N M D4 : ℕ) (X Y : Param4) : ℝ :=
  dot N X.p4_w Y.p4_w + dot M X.p4_pi Y.p4_pi + dot M X.p4_mu Y.p4_mu + dot D4 X.p4_aux Y.p4_aux

def dot5 (N M : ℕ) (X Y : Param5) : ℝ :=
  dot N X.p5_w Y.p5_w + dot M X.p5_pi Y.p5_pi + dot M X.p5_mu Y.p5_mu + dot N X.p5_y Y.p5_y + dot M X.p5_eta Y.p5_eta

def path_source_phase4 (L N M D4 : ℕ) (J : ℕ → Param4) (X_path : ℕ → Param4) : ℝ :=
  sumN (L + 1) (fun n => dot4 N M D4 (J n) (X_path n))

def FGF_Z4 {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4) (J : ℕ → Param4) : ComplexVal :=
  ⟨E.E_val (fun w => Real.cos (path_source_phase4 L N M D4 J (X_traj w))),
   E.E_val (fun w => Real.sin (path_source_phase4 L N M D4 J (X_traj w)))⟩

def zero_sources4 : ℕ → Param4 :=
  fun _ => { p4_w := fun _ => 0, p4_pi := fun _ => 0, p4_mu := fun _ => 0, p4_aux := fun _ => 0 }

theorem eq40_fgf4_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ := by
  have hphase0 : ∀ w, path_source_phase4 L N M D4 zero_sources4 (X_traj w) = 0 := by
    intro w
    unfold path_source_phase4 dot4 zero_sources4
    calc sumN (L + 1) (fun n =>
            dot N (fun _ => 0) (X_traj w n).p4_w + dot M (fun _ => 0) (X_traj w n).p4_pi +
            dot M (fun _ => 0) (X_traj w n).p4_mu + dot D4 (fun _ => 0) (X_traj w n).p4_aux)
      _ = sumN (L + 1) (fun _ => 0) := by
            apply sumN_ext; intro n _; rw [dot_zero_l, dot_zero_l, dot_zero_l, dot_zero_l]; ring
      _ = 0 := sumN_zero (L + 1)
  unfold FGF_Z4
  congr 1
  · calc E.E_val (fun w => Real.cos (path_source_phase4 L N M D4 zero_sources4 (X_traj w)))
      _ = E.E_val (fun _ => 1) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.cos_zero])
      _ = 1 := E.E_const 1
  · calc E.E_val (fun w => Real.sin (path_source_phase4 L N M D4 zero_sources4 (X_traj w)))
      _ = E.E_val (fun _ => 0) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.sin_zero])
      _ = 0 := E.E_const 0

def path_source_phase5 (L N M : ℕ) (J : ℕ → Param5) (X_path : ℕ → Param5) : ℝ :=
  sumN (L + 1) (fun n => dot5 N M (J n) (X_path n))

def FGF_Z5 {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param5) (J : ℕ → Param5) : ComplexVal :=
  ⟨E.E_val (fun w => Real.cos (path_source_phase5 L N M J (X_traj w))),
   E.E_val (fun w => Real.sin (path_source_phase5 L N M J (X_traj w)))⟩

def zero_sources5 : ℕ → Param5 :=
  fun _ => { p5_w := fun _ => 0, p5_pi := fun _ => 0, p5_mu := fun _ => 0,
             p5_y := fun _ => 0, p5_eta := fun _ => 0 }

theorem eq40b_fgf5_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param5) :
    FGF_Z5 E L N M X_traj zero_sources5 = ⟨1, 0⟩ := by
  have hphase0 : ∀ w, path_source_phase5 L N M zero_sources5 (X_traj w) = 0 := by
    intro w
    unfold path_source_phase5 dot5 zero_sources5
    calc sumN (L + 1) (fun n =>
            dot N (fun _ => 0) (X_traj w n).p5_w + dot M (fun _ => 0) (X_traj w n).p5_pi +
            dot M (fun _ => 0) (X_traj w n).p5_mu + dot N (fun _ => 0) (X_traj w n).p5_y +
            dot M (fun _ => 0) (X_traj w n).p5_eta)
      _ = sumN (L + 1) (fun _ => 0) := by
            apply sumN_ext; intro n _; rw [dot_zero_l, dot_zero_l, dot_zero_l, dot_zero_l, dot_zero_l]; ring
      _ = 0 := sumN_zero (L + 1)
  unfold FGF_Z5
  congr 1
  · calc E.E_val (fun w => Real.cos (path_source_phase5 L N M zero_sources5 (X_traj w)))
      _ = E.E_val (fun _ => 1) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.cos_zero])
      _ = 1 := E.E_const 1
  · calc E.E_val (fun w => Real.sin (path_source_phase5 L N M zero_sources5 (X_traj w)))
      _ = E.E_val (fun _ => 0) := E.E_ext _ _ (fun w => by rw [hphase0 w, Real.sin_zero])
      _ = 0 := E.E_const 0

def param4_head3 (X : Param4) : Param3 :=
  { p_w := X.p4_w, p_pi := X.p4_pi, p_mu := X.p4_mu }

def curr_aux4 (D4 : ℕ) (c4 : ℝ) (Xn Xhat : Param4) (F4_b fhat4_b : ℕ → ℝ) (b : ℕ) : Vec :=
  fun j => -c4 * F4_b b * Xhat.p4_aux j - (Real.sqrt (D4 : ℝ))⁻¹ * fhat4_b b * Xn.p4_aux j

def S_fourier_4sec_step_LHS
    (N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → Vec) (w_R : Vec)
    (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB)
    (F4_b fl4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ :=
  S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R
    (param4_head3 Xn) (param4_head3 Xnext) (param4_head3 Xhat) (param4_head3 J_n) aux s_of s_next_of
  + dot D4 J_n.p4_aux Xn.p4_aux
  + dot D4 Xhat.p4_aux (fun j => Xnext.p4_aux j - Xn.p4_aux j - c4 * sumN B (fun b => F4_b b * feat4 (s4_of b) j))
  + sumN B (fun b => fhat4_b b * (fl4_b b - (b_aux4 + (Real.sqrt (D4 : ℝ))⁻¹ * dot D4 Xn.p4_aux (feat4 (s4_of b)))))

def S_kin_4sec_step
    (N M D4 B : ℕ) (b_mu b_aux4 : ℝ)
    (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB)
    (fl4_b fhat4_b : ℕ → ℝ) : ℝ :=
  S_kin_src_aux_step N M B b_mu
    (param4_head3 Xn) (param4_head3 Xnext) (param4_head3 Xhat) (param4_head3 J_n) aux
  + dot D4 J_n.p4_aux Xn.p4_aux
  + dot D4 Xhat.p4_aux (fun j => Xnext.p4_aux j - Xn.p4_aux j)
  + sumN B (fun b => fhat4_b b * (fl4_b b - b_aux4))

def S_feature_4sec_step
    (N M D4 B : ℕ) (gamma cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → Vec) (w_R : Vec)
    (Xn Xhat : Param4) (aux : AuxFieldsB)
    (F4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ :=
  S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R
    (param4_head3 Xn) (param4_head3 Xhat) aux s_of s_next_of
  + sumN B (fun b => dot D4 (curr_aux4 D4 c4 Xn Xhat F4_b fhat4_b b) (feat4 (s4_of b)))

theorem eq41_multi_iteration_fourier_4sec_split
    (L N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param4)
    (aux_path : ℕ → AuxFieldsB)
    (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ)
    (s_of s_next_of s4_of : ℕ → ℕ → ℕ) :
    sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (fl4_path n) (fhat4_path n)) +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) := by
  rw [← sumN_plus]
  apply sumN_ext
  intro n _
  unfold S_fourier_4sec_step_LHS S_kin_4sec_step S_feature_4sec_step
  rw [eq07_fourier_exponent_kin_constr_upd_split]
  have h4upd :
      (fun j => (X_path (n + 1)).p4_aux j - (X_path n).p4_aux j -
        c4 * sumN B (fun b => F4_path n b * feat4 n (s4_of n b) j)) =
      (fun j => ((X_path (n + 1)).p4_aux j - (X_path n).p4_aux j) +
        (-c4) * sumN B (fun b => F4_path n b * feat4 n (s4_of n b) j)) := by
    ext j; ring
  rw [h4upd, dot_add_r, dot_sumN_swap D4 B (-c4) (Xhat_path n).p4_aux (F4_path n) (fun b => feat4 n (s4_of n b))]
  have h4batch :
      sumN B (fun b => dot D4 (fun j => -c4 * F4_path n b * (Xhat_path n).p4_aux j) (feat4 n (s4_of n b))) +
      sumN B (fun b => fhat4_path n b * (fl4_path n b - (b_aux4 + (Real.sqrt (D4 : ℝ))⁻¹ * dot D4 (X_path n).p4_aux (feat4 n (s4_of n b))))) =
      sumN B (fun b => fhat4_path n b * (fl4_path n b - b_aux4)) +
      sumN B (fun b => dot D4 (curr_aux4 D4 c4 (X_path n) (Xhat_path n) (F4_path n) (fhat4_path n) b) (feat4 n (s4_of n b))) := by
    rw [← sumN_plus, ← sumN_plus]
    apply sumN_ext; intro b _
    unfold curr_aux4 dot
    have hlin :
        sumN D4 (fun j => (-c4 * F4_path n b * (Xhat_path n).p4_aux j - (Real.sqrt (D4 : ℝ))⁻¹ * fhat4_path n b * (X_path n).p4_aux j) * feat4 n (s4_of n b) j) =
        sumN D4 (fun j => -c4 * F4_path n b * (Xhat_path n).p4_aux j * feat4 n (s4_of n b) j -
          (fhat4_path n b * (Real.sqrt (D4 : ℝ))⁻¹) * ((X_path n).p4_aux j * feat4 n (s4_of n b) j)) := by
      apply sumN_ext; intro j _; ring
    rw [hlin, sumN_minus, sumN_scale_l]
    ring
  linarith

theorem eq42_post_hst_4sec_phase_grouping
    (N M D4 : ℕ) (Xn Xnext Xhat Drift xi_step : Param4) :
    dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - Xn.p4_w j
        p4_pi  := fun j => Xnext.p4_pi j - Xn.p4_pi j
        p4_mu  := fun j => Xnext.p4_mu j - Xn.p4_mu j
        p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
    - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
    dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j)
        p4_pi  := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j)
        p4_mu  := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j)
        p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) } := by
  unfold dot4 dot
  dsimp only
  have hsec : ∀ (D : ℕ) (xh xn xnx dr xi : Vec),
      sumN D (fun j => xh j * (xnx j - xn j)) - sumN D (fun j => xh j * dr j) - sumN D (fun j => xh j * xi j) =
      sumN D (fun j => xh j * (xnx j - (xn j + dr j + xi j))) := by
    intro D xh xn xnx dr xi
    rw [← sumN_minus, ← sumN_minus]
    apply sumN_ext; intro j _; ring
  linarith [hsec N Xhat.p4_w Xn.p4_w Xnext.p4_w Drift.p4_w xi_step.p4_w,
            hsec M Xhat.p4_pi Xn.p4_pi Xnext.p4_pi Drift.p4_pi xi_step.p4_pi,
            hsec M Xhat.p4_mu Xn.p4_mu Xnext.p4_mu Drift.p4_mu xi_step.p4_mu,
            hsec D4 Xhat.p4_aux Xn.p4_aux Xnext.p4_aux Drift.p4_aux xi_step.p4_aux]

theorem eq42b_post_hst_5sec_phase_grouping
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param5) :
    dot5 N M Xhat
      { p5_w   := fun j => Xnext.p5_w j - Xn.p5_w j
        p5_pi  := fun j => Xnext.p5_pi j - Xn.p5_pi j
        p5_mu  := fun j => Xnext.p5_mu j - Xn.p5_mu j
        p5_y   := fun j => Xnext.p5_y j - Xn.p5_y j
        p5_eta := fun j => Xnext.p5_eta j - Xn.p5_eta j }
    - dot5 N M Xhat Drift - dot5 N M Xhat xi_step =
    dot5 N M Xhat
      { p5_w   := fun j => Xnext.p5_w j - (Xn.p5_w j + Drift.p5_w j + xi_step.p5_w j)
        p5_pi  := fun j => Xnext.p5_pi j - (Xn.p5_pi j + Drift.p5_pi j + xi_step.p5_pi j)
        p5_mu  := fun j => Xnext.p5_mu j - (Xn.p5_mu j + Drift.p5_mu j + xi_step.p5_mu j)
        p5_y   := fun j => Xnext.p5_y j - (Xn.p5_y j + Drift.p5_y j + xi_step.p5_y j)
        p5_eta := fun j => Xnext.p5_eta j - (Xn.p5_eta j + Drift.p5_eta j + xi_step.p5_eta j) } := by
  unfold dot5 dot
  dsimp only
  have hsec : ∀ (D : ℕ) (xh xn xnx dr xi : Vec),
      sumN D (fun j => xh j * (xnx j - xn j)) - sumN D (fun j => xh j * dr j) - sumN D (fun j => xh j * xi j) =
      sumN D (fun j => xh j * (xnx j - (xn j + dr j + xi j))) := by
    intro D xh xn xnx dr xi
    rw [← sumN_minus, ← sumN_minus]
    apply sumN_ext; intro j _; ring
  linarith [hsec N Xhat.p5_w Xn.p5_w Xnext.p5_w Drift.p5_w xi_step.p5_w,
            hsec M Xhat.p5_pi Xn.p5_pi Xnext.p5_pi Drift.p5_pi xi_step.p5_pi,
            hsec M Xhat.p5_mu Xn.p5_mu Xnext.p5_mu Drift.p5_mu xi_step.p5_mu,
            hsec N Xhat.p5_y Xn.p5_y Xnext.p5_y Drift.p5_y xi_step.p5_y,
            hsec M Xhat.p5_eta Xn.p5_eta Xnext.p5_eta Drift.p5_eta xi_step.p5_eta]

def mu_mix_pdf (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ :=
  (1 - eps) * gauss_pdf m_pi sig_pi a + eps * gauss_pdf m_mu0 sig_mu0 a

def rho_mix_from_densities (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ :=
  gauss_pdf m_pi sig_pi a / mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a

def likelihood_pi_over_mu0 (sig_pi sig_mu0 R_pi R_mu0 : ℝ) : ℝ :=
  (sig_mu0 / sig_pi) * Real.exp (-(R_pi ^ 2) / (2 * sig_pi ^ 2) + (R_mu0 ^ 2) / (2 * sig_mu0 ^ 2))

def rho_mix_rational (eps L_ratio : ℝ) : ℝ :=
  L_ratio / ((1 - eps) * L_ratio + eps)

theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    let R_pi    := a - m_pi
    let R_mu0   := a - m_mu0
    let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 R_pi R_mu0
    let pi_val  := gauss_pdf m_pi sig_pi a
    let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) := by
  dsimp only
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt h2pi_pos
  have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
  have hsmu0_ne : sig_mu0 ≠ 0 := ne_of_gt hsmu0
  have hpi_pos : 0 < gauss_pdf m_pi sig_pi a := by
    unfold gauss_pdf; positivity
  have hmu0_pos : 0 < gauss_pdf m_mu0 sig_mu0 a := by
    unfold gauss_pdf; positivity
  have h1me_pos : 0 < 1 - eps := by linarith
  have hmu_pos : 0 < mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a := by
    unfold mu_mix_pdf; nlinarith
  have hmu_ne : mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a ≠ 0 := ne_of_gt hmu_pos
  have hmu0_ne : gauss_pdf m_mu0 sig_mu0 a ≠ 0 := ne_of_gt hmu0_pos
  have hL_eq : likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) =
      gauss_pdf m_pi sig_pi a / gauss_pdf m_mu0 sig_mu0 a := by
    unfold likelihood_pi_over_mu0 gauss_pdf
    have hexp_ne : Real.exp (-((a - m_mu0) ^ 2) / (2 * sig_mu0 ^ 2)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hexp_div :
        Real.exp (-((a - m_pi) ^ 2) / (2 * sig_pi ^ 2) + (a - m_mu0) ^ 2 / (2 * sig_mu0 ^ 2)) =
        Real.exp (-((a - m_pi) ^ 2) / (2 * sig_pi ^ 2)) / Real.exp (-((a - m_mu0) ^ 2) / (2 * sig_mu0 ^ 2)) := by
      rw [← Real.exp_sub]
      congr 1; ring
    rw [hexp_div]
    field_simp
    ring
  have hrat : rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
      rho_mix_rational eps (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)) := by
    rw [hL_eq]
    unfold rho_mix_from_densities rho_mix_rational mu_mix_pdf
    have hden_rat : (1 - eps) * (gauss_pdf m_pi sig_pi a / gauss_pdf m_mu0 sig_mu0 a) + eps ≠ 0 := by
      have hp : 0 < (1 - eps) * (gauss_pdf m_pi sig_pi a / gauss_pdf m_mu0 sig_mu0 a) + eps := by positivity
      exact ne_of_gt hp
    field_simp
  have hrho_pos : 0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a :=
    div_pos hpi_pos hmu_pos
  have hrho_ub : rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ≤ 1 / (1 - eps) := by
    unfold rho_mix_from_densities
    rw [div_le_div_iff₀ hmu_pos h1me_pos]
    unfold mu_mix_pdf
    nlinarith
  have hp1 : mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a = gauss_pdf m_pi sig_pi a := by
    unfold rho_mix_from_densities
    field_simp
  have hp2 : mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) ≤
      (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a := by
    have hsq : mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) =
        gauss_pdf m_pi sig_pi a * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by
      calc mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
            (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2)
        _ = (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
              rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) *
            rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by ring
        _ = gauss_pdf m_pi sig_pi a * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a := by rw [hp1]
    rw [hsq]
    nlinarith
  exact ⟨hrat, ⟨hrho_pos, hrho_ub⟩, by norm_num, ⟨hp1, hp2⟩⟩

def P_mix_kernel (eps : ℝ) (P_pi P_mu0 : ℕ → ℕ → ℝ) (s sp : ℕ) : ℝ :=
  (1 - eps) * P_pi s sp + eps * P_mu0 s sp

theorem eq44_dynamic_mixture_markov_kernel_mass_conservation
    (S_cnt : ℕ) (eps : ℝ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1) :
    (∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1 := by
  have hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1 := by
    intro s hs
    unfold P_mix_kernel
    rw [sumN_plus, sumN_scale_l, sumN_scale_l, hpi s hs, hmu0 s hs]
    ring
  refine ⟨hrow, ?_⟩
  rw [sumN_comm]
  calc sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp))
    _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp)) := by
          apply sumN_ext; intro s _; rw [← sumN_scale_l]
    _ = sumN S_cnt p_cur := by
          apply sumN_ext; intro s hs; rw [hrow s hs]; ring
    _ = 1 := hp

theorem eq45_closed_canonical_covariance_lyapunov_symmetry
    (D : ℕ) (P A_dyn Sigma_step : Mat) (i k : ℕ)
    (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r) :
    let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
    mat_trans P_next i k = P_next i k := by
  dsimp only
  unfold mat_trans mat_add mat_mul
  rw [hsymS k i hk hi]
  congr 1
  calc sumN D (fun j => sumN D (fun m => A_dyn k m * P m j) * A_dyn i j)
    _ = sumN D (fun j => sumN D (fun m => A_dyn k m * P m j * A_dyn i j)) := by
          apply sumN_ext; intro j _; rw [← sumN_scale_r]
    _ = sumN D (fun m => sumN D (fun j => A_dyn k m * P m j * A_dyn i j)) := sumN_comm D D _
    _ = sumN D (fun m => sumN D (fun j => A_dyn i j * P j m) * A_dyn k m) := by
          apply sumN_ext; intro m hm
          rw [← sumN_scale_r]
          apply sumN_ext; intro j hj
          rw [hsymP j m hj hm]; ring

theorem eq46_functional_particle_pushforward_conservation
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sumN_comm]
    calc sumN Q (fun q => sumN S_cnt (fun s => wq q * ind_state q s))
      _ = sumN Q (fun q => wq q * sumN S_cnt (fun s => ind_state q s)) := by
            apply sumN_ext; intro q _; rw [← sumN_scale_l]
      _ = sumN Q wq := by apply sumN_ext; intro q hq; rw [hind q hq]; ring
      _ = 1 := hw
  · rw [sumN_comm]; apply sumN_ext; intro q hq
    calc sumN S_cnt (fun s => wq q * ind_state q s * z_next q i)
      _ = (wq q * z_next q i) * sumN S_cnt (fun s => ind_state q s) := by
            rw [← sumN_scale_l]; apply sumN_ext; intro s _; ring
      _ = wq q * z_next q i := by rw [hind q hq]; ring
  · rw [sumN_comm]; apply sumN_ext; intro q hq
    calc sumN S_cnt (fun s => wq q * ind_state q s * (z_next q i * z_next q k))
      _ = (wq q * (z_next q i * z_next q k)) * sumN S_cnt (fun s => ind_state q s) := by
            rw [← sumN_scale_l]; apply sumN_ext; intro s _; ring
      _ = wq q * (z_next q i * z_next q k) := by rw [hind q hq]; ring

theorem eq47_ngq_frechet_mean_and_symmetric_covariance_evolution
    (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ) :
    let z_bar  := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
    let C_ng   := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
                             ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
    (M_next k i = M_next i k) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← sumN_plus]; apply sumN_ext; intro q _; ring
  · symm; rw [← sumN_plus, ← sumN_plus, ← sumN_plus]; apply sumN_ext; intro q _; ring
  · have hzz : sumN Q (fun q => wq q * (z q k - sumN Q (fun q0 => wq q0 * z q0 k)) * (z q i - sumN Q (fun q0 => wq q0 * z q0 i))) =
        sumN Q (fun q => wq q * (z q i - sumN Q (fun q0 => wq q0 * z q0 i)) * (z q k - sumN Q (fun q0 => wq q0 * z q0 k))) := by
      apply sumN_ext; intro q _; ring
    have hdd : sumN Q (fun q => wq q * (dz q k - sumN Q (fun q0 => wq q0 * dz q0 k)) * (dz q i - sumN Q (fun q0 => wq q0 * dz q0 i))) =
        sumN Q (fun q => wq q * (dz q i - sumN Q (fun q0 => wq q0 * dz q0 i)) * (dz q k - sumN Q (fun q0 => wq q0 * dz q0 k))) := by
      apply sumN_ext; intro q _; ring
    linarith

def pos_part_R (x : ℝ) : ℝ := max x 0

def quenched_quantile_raw_weight (F_q F_star cw_norm c_star : ℝ) : ℝ :=
  (1 + (pos_part_R (|F_q| / F_star - 1)) ^ 2 + (pos_part_R (cw_norm / c_star - 1)) ^ 2)⁻¹

def span_cov_rect_base (S_cnt _N : ℕ) (inv_N : ℝ) (Phi Psi M_s : Mat) : Mat :=
  fun j1 j2 => inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M_s s1 s2 * Psi s2 j2))

theorem eq48_quenched_quantile_damping_bessel_and_rect_gram
    (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q) :
    let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm    := sumN Q omega_raw
    let w_R_q     := fun q => omega_raw q / Z_norm
    let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1
    let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2
    let K_L       := gram_from_Phi N inv_N Phi
    let K_R       := gram_from_Phi N inv_N Psi
    (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    (frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))) := by
  dsimp only
  set omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
  have hom_bd : ∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1 := by
    intro q
    dsimp [omega_raw, quenched_quantile_raw_weight]
    have hd1 : 1 ≤ 1 + (pos_part_R (|F_vec q| / F_star - 1)) ^ 2 + (pos_part_R (cw_norm_vec q / c_star - 1)) ^ 2 := by
      nlinarith [sq_nonneg (pos_part_R (|F_vec q| / F_star - 1)), sq_nonneg (pos_part_R (cw_norm_vec q / c_star - 1))]
    have hd0 : 0 < 1 + (pos_part_R (|F_vec q| / F_star - 1)) ^ 2 + (pos_part_R (cw_norm_vec q / c_star - 1)) ^ 2 := by linarith
    exact ⟨inv_pos.mpr hd0, inv_le_one_of_one_le₀ hd1⟩
  have h_sum_ge_pair : ∀ n (g : ℕ → ℝ), 2 ≤ n → (∀ q, 0 ≤ g q) → g 0 + g 1 ≤ sumN n g := by
    intro n g hn hg
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero => change g 0 + g 1 ≤ sumN 2 g; rw [sumN_succ, sumN_succ, sumN_zero_len]; linarith
    | succ k ih =>
      have hstep : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [hstep, sumN_succ]; linarith [ih, hg (2 + k)]
  have h_elem_le_sum : ∀ n (g : ℕ → ℝ) q, q < n → (∀ r, r < n → 0 ≤ g r) → g q ≤ sumN n g := by
    intro n g
    induction n with
    | zero => intro q hq; omega
    | succ k ih =>
      intro q hq hg; rw [sumN_succ]
      by_cases hqk : q = k
      · rw [hqk]; linarith [sumN_nonneg k g (fun r hr => hg r (Nat.lt_succ_of_lt hr))]
      · have hq_lt : q < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) hqk
        linarith [ih q hq_lt (fun r hr => hg r (Nat.lt_succ_of_lt hr)), hg k (Nat.lt_succ_self k)]
  have h_elem_lt_sum_of_pos : ∀ n (g : ℕ → ℝ) q, 2 ≤ n → q < n → (∀ r, 0 < g r) → g q < sumN n g := by
    intro n g q hn hq hg
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero =>
      change q < 2 at hq; change g q < sumN 2 g; rw [sumN_succ, sumN_succ, sumN_zero_len]
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> linarith [hg 0, hg 1]
    | succ k ih =>
      have hstep : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [hstep] at hq ⊢; rw [sumN_succ]
      by_cases hqk : q = 2 + k
      · subst hqk
        have hpair := h_sum_ge_pair (2 + k) g (by omega) (fun r => le_of_lt (hg r))
        linarith [hg 0, hg 1, hpair]
      · have hq_lt : q < 2 + k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) hqk
        linarith [ih hq_lt, hg (2 + k)]
  have hZ_ge : omega_raw 0 + omega_raw 1 ≤ sumN Q omega_raw :=
    h_sum_ge_pair Q omega_raw hQ2 (fun q => le_of_lt (hom_bd q).1)
  have hZ_pos : 0 < sumN Q omega_raw := by linarith [(hom_bd 0).1, (hom_bd 1).1, hZ_ge]
  have hZ_ne : sumN Q omega_raw ≠ 0 := ne_of_gt hZ_pos
  have hw_sum : sumN Q (fun q => omega_raw q / sumN Q omega_raw) = 1 := by
    calc sumN Q (fun q => omega_raw q / sumN Q omega_raw)
      _ = sumN Q (fun q => omega_raw q * (sumN Q omega_raw)⁻¹) := by apply sumN_ext; intro q _; ring
      _ = sumN Q omega_raw * (sumN Q omega_raw)⁻¹ := sumN_scale_r Q _ _
      _ = 1 := mul_inv_cancel₀ hZ_ne
  refine ⟨hom_bd, ⟨hZ_pos, hw_sum⟩, ?_, ?_⟩
  · set f_term := fun q => (omega_raw q / sumN Q omega_raw) - (omega_raw q / sumN Q omega_raw) ^ 2
    have hw_lt1 : ∀ q, q < Q → omega_raw q / sumN Q omega_raw < 1 := by
      intro q hq; rw [div_lt_one hZ_pos]; exact h_elem_lt_sum_of_pos Q omega_raw q hQ2 hq (fun r => (hom_bd r).1)
    have hf_nn : ∀ q, q < Q → 0 ≤ f_term q := by
      intro q hq; dsimp [f_term]
      have h1 : 0 < omega_raw q / sumN Q omega_raw := div_pos (hom_bd q).1 hZ_pos
      have h2 := hw_lt1 q hq
      nlinarith
    have hf0_pos : 0 < f_term 0 := by
      dsimp [f_term]
      have h1 : 0 < omega_raw 0 / sumN Q omega_raw := div_pos (hom_bd 0).1 hZ_pos
      have h2 := hw_lt1 0 (by omega)
      nlinarith
    have hf0_le : f_term 0 ≤ sumN Q f_term := h_elem_le_sum Q f_term 0 (by omega) hf_nn
    have hdiff_pos : 0 < sumN Q f_term := lt_of_lt_of_le hf0_pos hf0_le
    dsimp [f_term] at hdiff_pos
    rw [sumN_minus, hw_sum] at hdiff_pos
    exact hdiff_pos
  · unfold frob_inner span_cov_rect_base gram_from_Phi
    have hrow : ∀ i,
        sumN N (fun j =>
          (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
          (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j)))) =
        sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
            (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
            (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
      intro i
      calc sumN N (fun j =>
              (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
              (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))))
        _ = sumN N (fun j =>
              sumN S_cnt (fun s1 => sumN S_cnt (fun t1 =>
                sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
                  (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                  (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
              apply sumN_ext; intro j _
              have hmul1 :
                  (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
                  (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))) =
                  (inv_N * inv_N) *
                    (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j)) *
                     sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))) := by ring
              rw [hmul1, sumN_mul_prod, ← sumN_scale_l]
              apply sumN_ext; intro s1 _; rw [← sumN_scale_l]
              apply sumN_ext; intro t1 _; rw [sumN_mul_prod, ← sumN_scale_l]
              apply sumN_ext; intro s2 _; rw [← sumN_scale_l]
              apply sumN_ext; intro t2 _; ring
        _ = sumN S_cnt (fun s1 => sumN N (fun j =>
              sumN S_cnt (fun t1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := sumN_comm N S_cnt _
        _ = sumN S_cnt (fun s1 => sumN S_cnt (fun t1 =>
              sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
                sumN N (fun j =>
                  (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                  (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
              apply sumN_ext; intro s1 _; rw [sumN_comm N S_cnt]
              apply sumN_ext; intro t1 _; rw [sumN_comm N S_cnt]
              apply sumN_ext; intro s2 _; rw [sumN_comm N S_cnt]
        _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
              sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
              apply sumN_ext; intro s1 _; rw [sumN_comm S_cnt S_cnt]
              apply sumN_ext; intro s2 _; apply sumN_ext; intro t1 _; apply sumN_ext; intro t2 _
              calc sumN N (fun j => (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2)
                _ = sumN N (fun j => ((inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * inv_N * M2 t1 t2) * (Psi s2 j * Psi t2 j)) := by
                      apply sumN_ext; intro j _; ring
                _ = (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2 := by
                      rw [sumN_scale_l]; ring
    calc sumN N (fun i => sumN N (fun j =>
            (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
            (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j)))))
      _ = sumN N (fun i =>
            sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
              sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
            apply sumN_ext; intro i _; exact hrow i
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
              sumN N (fun i =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
            rw [sumN_comm N S_cnt]; apply sumN_ext; intro s1 _
            rw [sumN_comm N S_cnt]; apply sumN_ext; intro s2 _
            rw [sumN_comm N S_cnt]; apply sumN_ext; intro t1 _
            rw [sumN_comm N S_cnt]
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
              (inv_N * sumN N (fun i => Phi s1 i * Phi t1 i)) * M1 s1 s2 *
              (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
            apply sumN_ext; intro s1 _; apply sumN_ext; intro s2 _
            apply sumN_ext; intro t1 _; apply sumN_ext; intro t2 _
            calc sumN N (fun i => (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)
              _ = sumN N (fun i => (inv_N * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2) * (Phi s1 i * Phi t1 i)) := by
                    apply sumN_ext; intro i _; ring
              _ = (inv_N * sumN N (fun i => Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2 := by
                    rw [sumN_scale_l]; ring

end DMFTFoundations
