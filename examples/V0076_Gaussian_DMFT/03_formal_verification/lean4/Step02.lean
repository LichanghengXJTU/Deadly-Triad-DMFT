import DMFTFoundations
noncomputable section
namespace V0076Cert
open DMFTFoundations

theorem v0076_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hB : 0 < B)
    (s s_next : ℕ)
    (sig_pi eta_w eta_pi gamma rho Delta R_act kc ka b_mu : ℝ)
    (phi : ℕ → Vec) (psi w w_R theta_pi theta_mu : Vec)
    {Y1 Y2 Y3 : Type} (t1 : Y1) (t2 : Y1 → Y2)
    (t3 : Y1 → Y2 → Y3) (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (dot N
        (fun j => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (kc * rho * Delta * phi s j)) w_R =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (kc * rho * Delta) * dot N (phi s) w_R) ∧
    (dot M
        (fun j => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((ka * force_pi sig_pi rho Delta R_act) * psi j)) theta_pi =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (ka * force_pi sig_pi rho Delta R_act) * dot M psi theta_pi) ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / (sig_pi ^ 2))) ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (b_mu + dot M theta_mu psi / Real.sqrt (M : ℝ) -
        dot M theta_pi psi / Real.sqrt (M : ℝ) =
      b_mu + dot M (fun j => theta_mu j - theta_pi j) psi / Real.sqrt (M : ℝ)) := by
  have hdirac :
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    have hinner : ∀ y1 : Y1,
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)) =
        G y1 (t2 y1) (t3 y1 (t2 y1)) := by
      intro y1
      exact eq06_dirac_embedding_elimination (t2 y1) (t3 y1)
        (fun y2 y3 => G y1 y2 y3)
    simpa [dirac_eval] using hinner t1
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hw :
      dot N
          (fun j => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (kc * rho * Delta * phi s j)) w_R =
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (kc * rho * Delta) * dot N (phi s) w_R := by
    let c : ℝ := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
    change dot N (fun j => c * (kc * rho * Delta * phi s j)) w_R =
      c * (kc * rho * Delta) * dot N (phi s) w_R
    calc
      dot N (fun j => c * (kc * rho * Delta * phi s j)) w_R
          = c * dot N (fun j => (kc * rho * Delta) * phi s j) w_R := by
              exact dot_scale_l N c (fun j => (kc * rho * Delta) * phi s j) w_R
      _ = c * ((kc * rho * Delta) * dot N (phi s) w_R) := by
              rw [dot_scale_l N (kc * rho * Delta) (phi s) w_R]
      _ = c * (kc * rho * Delta) * dot N (phi s) w_R := by ring
  have hpi :
      dot M
          (fun j => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((ka * force_pi sig_pi rho Delta R_act) * psi j)) theta_pi =
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (ka * force_pi sig_pi rho Delta R_act) * dot M psi theta_pi := by
    let c : ℝ := eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))
    change dot M
        (fun j => c * ((ka * force_pi sig_pi rho Delta R_act) * psi j)) theta_pi =
      c * (ka * force_pi sig_pi rho Delta R_act) * dot M psi theta_pi
    calc
      dot M (fun j => c * ((ka * force_pi sig_pi rho Delta R_act) * psi j)) theta_pi
          = c * dot M (fun j =>
              (ka * force_pi sig_pi rho Delta R_act) * psi j) theta_pi := by
              exact dot_scale_l M c
                (fun j => (ka * force_pi sig_pi rho Delta R_act) * psi j) theta_pi
      _ = c * ((ka * force_pi sig_pi rho Delta R_act) * dot M psi theta_pi) := by
              rw [dot_scale_l M (ka * force_pi sig_pi rho Delta R_act) psi theta_pi]
      _ = c * (ka * force_pi sig_pi rho Delta R_act) * dot M psi theta_pi := by ring
  have hforce :
      force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act) * (1 / (sig_pi ^ 2)) := by
    simp [force_pi, div_eq_mul_inv]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg B)
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := by
    intro hz
    have hzero : (0 : ℝ) = (N : ℝ) := by
      calc
        (0 : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by simp [hz]
        _ = (N : ℝ) := hNsq
    exact hNne hzero.symm
  have hBsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro hz
    have hzero : (0 : ℝ) = (B : ℝ) := by
      calc
        (0 : ℝ) = Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) := by simp [hz]
        _ = (B : ℝ) := hBsq
    exact hBne hzero.symm
  have hbatch :
      Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
    rw [← mul_div_assoc]
    rw [div_eq_div_iff (mul_ne_zero hBne hNsqrt_ne)
      (mul_ne_zero hBsqrt_ne hNsqrt_ne)]
    calc
      (Real.sqrt (B : ℝ) * eta_w) *
          (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          = eta_w * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
              Real.sqrt (N : ℝ) := by ring
      _ = eta_w * (B : ℝ) * Real.sqrt (N : ℝ) := by rw [hBsq]
      _ = eta_w * ((B : ℝ) * Real.sqrt (N : ℝ)) := by ring
  have htau :
      b_mu + dot M theta_mu psi / Real.sqrt (M : ℝ) -
          dot M theta_pi psi / Real.sqrt (M : ℝ) =
        b_mu + dot M (fun j => theta_mu j - theta_pi j) psi /
          Real.sqrt (M : ℝ) := by
    calc
      b_mu + dot M theta_mu psi / Real.sqrt (M : ℝ) -
          dot M theta_pi psi / Real.sqrt (M : ℝ)
          = b_mu + (dot M theta_mu psi / Real.sqrt (M : ℝ) -
              dot M theta_pi psi / Real.sqrt (M : ℝ)) := by rw [add_sub_assoc]
      _ = b_mu + ((dot M theta_mu psi - dot M theta_pi psi) /
              Real.sqrt (M : ℝ)) := by rw [← sub_div]
      _ = b_mu + (dot M (fun j => theta_mu j - theta_pi j) psi /
              Real.sqrt (M : ℝ)) := by
              rw [← dot_sub_l M theta_mu theta_pi psi]
  exact ⟨hdirac, ⟨htd, ⟨hw, ⟨hpi, ⟨hforce, ⟨hbatch, htau⟩⟩⟩⟩⟩⟩

end V0076Cert
