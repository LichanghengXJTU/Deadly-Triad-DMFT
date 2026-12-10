import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

private theorem step03_pointwise
    (B sqrtN sqrtM gamma eta_w eta_pi sigma_pi_sq b_mu b_pi : ℝ)
    (J_w J_pi J_mu J_F : ℝ)
    (F_hat Delta_hat tau_hat w_hat theta_pi_hat : ℝ)
    (F_cur F_next i_next Delta reward rho tau : ℝ)
    (w phi phip psi theta_pi theta_mu : ℝ)
    (f_star R_act : ℝ) :
    J_w * w + J_pi * theta_pi + J_mu * theta_mu + J_F * F_cur
      + F_hat * (F_next - i_next - gamma * rho * F_cur)
      + Delta_hat * (Delta - reward - gamma * w * phip / sqrtN + w * phi / sqrtN)
      + tau_hat * (tau - b_mu + b_pi + theta_pi * psi / sqrtM - theta_mu * psi / sqrtM)
      - w_hat * eta_w * F_cur * rho * Delta * phi / (B * sqrtN)
      - theta_pi_hat * eta_pi * f_star * rho * Delta * R_act * psi / (B * sqrtM * sigma_pi_sq)
    =
    (J_w * w + J_pi * theta_pi + J_mu * theta_mu + J_F * F_cur
      + F_hat * (F_next - i_next - gamma * rho * F_cur)
      + Delta_hat * (Delta - reward)
      + tau_hat * (tau - b_mu + b_pi))
    + ((Delta_hat * w / sqrtN - eta_w * w_hat * F_cur * rho * Delta / (B * sqrtN)) * phi
      + (-(gamma * Delta_hat * w / sqrtN)) * phip
      + (tau_hat * (theta_pi - theta_mu) / sqrtM - theta_pi_hat * eta_pi * f_star * rho * Delta * R_act / (B * sqrtM * sigma_pi_sq)) * psi) := by
  ring

theorem v0034_ngq_step03_fourier_trace_split
    (N M B : ℕ)
    (gamma eta_w eta_pi sigma_pi_sq b_mu b_pi S_src : ℝ)
    (J_w J_pi J_mu J_F : ℕ → ℕ → ℝ)
    (F_hat Delta_hat tau_hat : ℕ → ℕ → ℝ)
    (w_hat theta_pi_hat theta_mu_hat : ℕ → ℝ)
    (F_cur F_next i_next Delta reward rho tau : ℕ → ℕ → ℝ)
    (w_vec theta_pi_vec theta_mu_vec : ℕ → ℝ)
    (w_vec_next theta_pi_vec_next theta_mu_vec_next : ℕ → ℝ)
    (phi phip psi f_star R_act : ℕ → ℕ → ℝ) :
    S_src
      + sumN N (fun n =>
          w_hat n * (w_vec_next n - w_vec n)
          + theta_pi_hat n * (theta_pi_vec_next n - theta_pi_vec n)
          + theta_mu_hat n * (theta_mu_vec_next n - theta_mu_vec n))
      + sumN N (fun n => sumN B (fun b =>
          J_w n b * w_vec n
          + J_pi n b * theta_pi_vec n
          + J_mu n b * theta_mu_vec n
          + J_F n b * F_cur n b
          + F_hat n b * (F_next n b - i_next n b - gamma * rho n b * F_cur n b)
          + Delta_hat n b * (Delta n b - reward n b
              - gamma * w_vec n * phip n b / Real.sqrt (N : ℝ)
              + w_vec n * phi n b / Real.sqrt (N : ℝ))
          + tau_hat n b * (tau n b - b_mu + b_pi
              + theta_pi_vec n * psi n b / Real.sqrt (M : ℝ)
              - theta_mu_vec n * psi n b / Real.sqrt (M : ℝ))
          - w_hat n * eta_w * F_cur n b * rho n b * Delta n b * phi n b
              / ((B : ℝ) * Real.sqrt (N : ℝ))
          - theta_pi_hat n * eta_pi * f_star n b * rho n b * Delta n b
              * R_act n b * psi n b
              / ((B : ℝ) * Real.sqrt (M : ℝ) * sigma_pi_sq)))
    =
    (S_src
      + sumN N (fun n =>
          w_hat n * (w_vec_next n - w_vec n)
          + theta_pi_hat n * (theta_pi_vec_next n - theta_pi_vec n)
          + theta_mu_hat n * (theta_mu_vec_next n - theta_mu_vec n))
      + sumN N (fun n => sumN B (fun b =>
          J_w n b * w_vec n
          + J_pi n b * theta_pi_vec n
          + J_mu n b * theta_mu_vec n
          + J_F n b * F_cur n b
          + F_hat n b * (F_next n b - i_next n b - gamma * rho n b * F_cur n b)
          + Delta_hat n b * (Delta n b - reward n b)
          + tau_hat n b * (tau n b - b_mu + b_pi))))
      + sumN N (fun n => sumN B (fun b =>
          (Delta_hat n b * w_vec n / Real.sqrt (N : ℝ)
            - eta_w * w_hat n * F_cur n b * rho n b * Delta n b
                / ((B : ℝ) * Real.sqrt (N : ℝ))) * phi n b
          + (-(gamma * Delta_hat n b * w_vec n / Real.sqrt (N : ℝ))) * phip n b
          + (tau_hat n b * (theta_pi_vec n - theta_mu_vec n) / Real.sqrt (M : ℝ)
            - theta_pi_hat n * eta_pi * f_star n b * rho n b * Delta n b * R_act n b
                / ((B : ℝ) * Real.sqrt (M : ℝ) * sigma_pi_sq)) * psi n b)) := by
  let bigTot : ℕ → ℕ → ℝ := fun n b =>
    J_w n b * w_vec n
    + J_pi n b * theta_pi_vec n
    + J_mu n b * theta_mu_vec n
    + J_F n b * F_cur n b
    + F_hat n b * (F_next n b - i_next n b - gamma * rho n b * F_cur n b)
    + Delta_hat n b * (Delta n b - reward n b
        - gamma * w_vec n * phip n b / Real.sqrt (N : ℝ)
        + w_vec n * phi n b / Real.sqrt (N : ℝ))
    + tau_hat n b * (tau n b - b_mu + b_pi
        + theta_pi_vec n * psi n b / Real.sqrt (M : ℝ)
        - theta_mu_vec n * psi n b / Real.sqrt (M : ℝ))
    - w_hat n * eta_w * F_cur n b * rho n b * Delta n b * phi n b
        / ((B : ℝ) * Real.sqrt (N : ℝ))
    - theta_pi_hat n * eta_pi * f_star n b * rho n b * Delta n b
        * R_act n b * psi n b
        / ((B : ℝ) * Real.sqrt (M : ℝ) * sigma_pi_sq)
  let bigKin : ℕ → ℕ → ℝ := fun n b =>
    J_w n b * w_vec n
    + J_pi n b * theta_pi_vec n
    + J_mu n b * theta_mu_vec n
    + J_F n b * F_cur n b
    + F_hat n b * (F_next n b - i_next n b - gamma * rho n b * F_cur n b)
    + Delta_hat n b * (Delta n b - reward n b)
    + tau_hat n b * (tau n b - b_mu + b_pi)
  let bigFeat : ℕ → ℕ → ℝ := fun n b =>
    (Delta_hat n b * w_vec n / Real.sqrt (N : ℝ)
      - eta_w * w_hat n * F_cur n b * rho n b * Delta n b
          / ((B : ℝ) * Real.sqrt (N : ℝ))) * phi n b
    + (-(gamma * Delta_hat n b * w_vec n / Real.sqrt (N : ℝ))) * phip n b
    + (tau_hat n b * (theta_pi_vec n - theta_mu_vec n) / Real.sqrt (M : ℝ)
      - theta_pi_hat n * eta_pi * f_star n b * rho n b * Delta n b * R_act n b
          / ((B : ℝ) * Real.sqrt (M : ℝ) * sigma_pi_sq)) * psi n b
  let vecSum : ℝ := sumN N (fun n =>
    w_hat n * (w_vec_next n - w_vec n)
    + theta_pi_hat n * (theta_pi_vec_next n - theta_pi_vec n)
    + theta_mu_hat n * (theta_mu_vec_next n - theta_mu_vec n))
  change S_src + vecSum + sumN N (fun n => sumN B (fun b => bigTot n b))
      = (S_src + vecSum + sumN N (fun n => sumN B (fun b => bigKin n b)))
        + sumN N (fun n => sumN B (fun b => bigFeat n b))
  have hpt : ∀ n b, bigTot n b = bigKin n b + bigFeat n b := by
    intro n b
    dsimp [bigTot, bigKin, bigFeat]
    exact step03_pointwise
      (B : ℝ) (Real.sqrt (N : ℝ)) (Real.sqrt (M : ℝ))
      gamma eta_w eta_pi sigma_pi_sq b_mu b_pi
      (J_w n b) (J_pi n b) (J_mu n b) (J_F n b)
      (F_hat n b) (Delta_hat n b) (tau_hat n b)
      (w_hat n) (theta_pi_hat n)
      (F_cur n b) (F_next n b) (i_next n b)
      (Delta n b) (reward n b) (rho n b) (tau n b)
      (w_vec n) (phi n b) (phip n b) (psi n b)
      (theta_pi_vec n) (theta_mu_vec n)
      (f_star n b) (R_act n b)
  have hinner : ∀ n, sumN B (fun b => bigTot n b)
      = sumN B (fun b => bigKin n b) + sumN B (fun b => bigFeat n b) := by
    intro n
    calc
      sumN B (fun b => bigTot n b)
          = sumN B (fun b => bigKin n b + bigFeat n b) := by
              apply sumN_ext
              intro b hb
              exact hpt n b
      _ = sumN B (fun b => bigKin n b) + sumN B (fun b => bigFeat n b) := by
              rw [sumN_plus]
  have hsum :
      sumN N (fun n => sumN B (fun b => bigTot n b))
        = sumN N (fun n => sumN B (fun b => bigKin n b))
          + sumN N (fun n => sumN B (fun b => bigFeat n b)) := by
    calc
      sumN N (fun n => sumN B (fun b => bigTot n b))
          = sumN N (fun n => sumN B (fun b => bigKin n b)
              + sumN B (fun b => bigFeat n b)) := by
              apply sumN_ext
              intro n hn
              exact hinner n
      _ = sumN N (fun n => sumN B (fun b => bigKin n b))
            + sumN N (fun n => sumN B (fun b => bigFeat n b)) := by
              rw [sumN_plus]
  calc
    S_src + vecSum + sumN N (fun n => sumN B (fun b => bigTot n b))
        = S_src + vecSum + (sumN N (fun n => sumN B (fun b => bigKin n b))
            + sumN N (fun n => sumN B (fun b => bigFeat n b))) := by
            rw [hsum]
    _ = (S_src + vecSum + sumN N (fun n => sumN B (fun b => bigKin n b)))
          + sumN N (fun n => sumN B (fun b => bigFeat n b)) := by
            ring

end V0034Cert

end
