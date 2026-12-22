import DMFTFoundations

noncomputable section

namespace V0058Cert

open DMFTFoundations

theorem v0058_ngq_step05_trace_Q_parameters
    (N M B : ℕ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hB : B ≠ 0)
    (eta_w eta_pi sig_pi : ℝ)
    (hsig : sig_pi ≠ 0)
    (kc ka rho delta r_act : ℕ → ℝ) :
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2) =
      (eta_w ^ 2 / ((B : ℝ) * (N : ℝ))) *
        sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2) =
      (eta_pi ^ 2 / ((B : ℝ) * (M : ℝ) * sig_pi ^ 4)) *
        sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
            ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b))) =
      (eta_w * eta_pi /
          ((B : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
        sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b)) := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_ne hN_nonneg (Ne.symm hN_ne)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_ne hM_nonneg (Ne.symm hM_ne)
  have hsN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_nonneg
  have hsM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_nonneg
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos_of_pos hN_pos
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos_of_pos hM_pos
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtN_pos
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtM_pos
  have hsig2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hsig4_ne : sig_pi ^ 4 ≠ 0 := pow_ne_zero 4 hsig

  have hcoef_w : (1 / (B : ℝ)) * (eta_w ^ 2 / (N : ℝ)) =
      eta_w ^ 2 / ((B : ℝ) * (N : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

  have hcoef_pi : (1 / (B : ℝ)) * (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) =
      eta_pi ^ 2 / (((B : ℝ) * (M : ℝ)) * sig_pi ^ 4) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

  have hcoef_wp : (1 / (B : ℝ)) *
      (eta_w * eta_pi / (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) =
      eta_w * eta_pi /
        ((B : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

  have h_w_point : ∀ b : ℕ,
      ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2 =
        (eta_w ^ 2 / (N : ℝ)) * ((kc b) ^ 2 * (rho b * delta b) ^ 2) := by
    intro b
    calc
      ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2
          = (eta_w / Real.sqrt (N : ℝ)) ^ 2 * (kc b * rho b * delta b) ^ 2 := by ring
      _ = (eta_w ^ 2 / Real.sqrt (N : ℝ) ^ 2) * (kc b * rho b * delta b) ^ 2 := by rw [div_pow]
      _ = (eta_w ^ 2 / (N : ℝ)) * (kc b * rho b * delta b) ^ 2 := by rw [hsN]
      _ = (eta_w ^ 2 / (N : ℝ)) * ((kc b) ^ 2 * (rho b * delta b) ^ 2) := by ring

  have hsig_pow : (sig_pi ^ 2) ^ 2 = sig_pi ^ 4 := by ring

  have hden_pi : (Real.sqrt (M : ℝ) * sig_pi ^ 2) ^ 2 =
      Real.sqrt (M : ℝ) ^ 2 * (sig_pi ^ 2) ^ 2 := by ring

  have h_pi_point : ∀ b : ℕ,
      ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2 =
        (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
          ((ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by
    intro b
    calc
      ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2
          = (eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) ^ 2 *
              (ka b * rho b * delta b * r_act b) ^ 2 := by ring
      _ = (eta_pi ^ 2 / (Real.sqrt (M : ℝ) * sig_pi ^ 2) ^ 2) *
              (ka b * rho b * delta b * r_act b) ^ 2 := by rw [div_pow]
      _ = (eta_pi ^ 2 / (Real.sqrt (M : ℝ) ^ 2 * (sig_pi ^ 2) ^ 2)) *
              (ka b * rho b * delta b * r_act b) ^ 2 := by rw [hden_pi]
      _ = (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
              (ka b * rho b * delta b * r_act b) ^ 2 := by rw [hsM, hsig_pow]
      _ = (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
              ((ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by ring

  have hcoeff_cross : (eta_w / Real.sqrt (N : ℝ)) *
        (eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) =
        (eta_w * eta_pi) /
          (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

  have h_wp_point : ∀ b : ℕ,
      (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
        ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b)) =
      (eta_w * eta_pi /
          (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
        (kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by
    intro b
    calc
      (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
        ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b))
          = ((eta_w / Real.sqrt (N : ℝ)) *
              (eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2))) *
              (kc b * rho b * delta b * (ka b * rho b * delta b * r_act b)) := by ring
      _ = (eta_w * eta_pi /
            (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
              (kc b * rho b * delta b * (ka b * rho b * delta b * r_act b)) := by
              rw [hcoeff_cross]
      _ = (eta_w * eta_pi /
            (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
              (kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by ring

  have hsum_w :
      sumN B (fun b =>
        ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2) =
      (eta_w ^ 2 / (N : ℝ)) *
        sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2) := by
    calc
      sumN B (fun b =>
          ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2)
          = sumN B (fun b =>
              (eta_w ^ 2 / (N : ℝ)) * ((kc b) ^ 2 * (rho b * delta b) ^ 2)) := by
              exact sumN_ext B _ _ (fun b _ => h_w_point b)
      _ = (eta_w ^ 2 / (N : ℝ)) *
            sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2) := by
              exact sumN_scale_l B (eta_w ^ 2 / (N : ℝ))
                (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2)

  have hsum_pi :
      sumN B (fun b =>
        ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2) =
      (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
        sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by
    calc
      sumN B (fun b =>
          ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2)
          = sumN B (fun b =>
              (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
                ((ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2)) := by
              exact sumN_ext B _ _ (fun b _ => h_pi_point b)
      _ = (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
            sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by
              exact sumN_scale_l B (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4))
                (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2)

  have hsum_wp :
      sumN B (fun b =>
        (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
          ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b))) =
      (eta_w * eta_pi /
          (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
        sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by
    calc
      sumN B (fun b =>
          (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
            ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b)))
          = sumN B (fun b =>
              (eta_w * eta_pi /
                (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
                (kc b * ka b * (rho b * delta b) ^ 2 * r_act b)) := by
              exact sumN_ext B _ _ (fun b _ => h_wp_point b)
      _ = (eta_w * eta_pi /
            (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
            sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by
              exact sumN_scale_l B
                (eta_w * eta_pi /
                  (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2))
                (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b)

  constructor
  · calc
      (1 / (B : ℝ)) *
          sumN B (fun b =>
            ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2)
          = (1 / (B : ℝ)) *
              ((eta_w ^ 2 / (N : ℝ)) *
                sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2)) := by
              rw [hsum_w]
      _ = ((1 / (B : ℝ)) * (eta_w ^ 2 / (N : ℝ))) *
              sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2) := by
              rw [← mul_assoc]
      _ = (eta_w ^ 2 / ((B : ℝ) * (N : ℝ))) *
              sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2) := by
              rw [hcoef_w]

  constructor
  · calc
      (1 / (B : ℝ)) *
          sumN B (fun b =>
            ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2)
          = (1 / (B : ℝ)) *
              ((eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4)) *
                sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2)) := by
              rw [hsum_pi]
      _ = ((1 / (B : ℝ)) * (eta_pi ^ 2 / ((M : ℝ) * sig_pi ^ 4))) *
              sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by
              rw [← mul_assoc]
      _ = (eta_pi ^ 2 / (((B : ℝ) * (M : ℝ)) * sig_pi ^ 4)) *
              sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2) := by
              rw [hcoef_pi]

  · calc
      (1 / (B : ℝ)) *
          sumN B (fun b =>
            (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
              ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b)))
          = (1 / (B : ℝ)) *
              ((eta_w * eta_pi /
                  (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
                sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b)) := by
              rw [hsum_wp]
      _ = ((1 / (B : ℝ)) *
              (eta_w * eta_pi /
                (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2))) *
              sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by
              rw [← mul_assoc]
      _ = (eta_w * eta_pi /
              ((B : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
              sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b) := by
              rw [hcoef_wp]

end V0058Cert
