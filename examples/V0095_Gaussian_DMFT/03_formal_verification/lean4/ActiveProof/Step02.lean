import DMFTFoundations

noncomputable section

namespace V0095Cert

open DMFTFoundations

theorem v0095_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta m_mu m_pi k_c k_a eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval s
      (fun s1 => dirac_eval s_next
        (fun s2 => dirac_eval s (fun s3 => G s1 s2 s3))) = G s s_next s) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta (m_mu - m_pi) =
      (rho * Delta * (m_mu - m_pi)) * (1 / sig_pi ^ 2)) ∧
    (force_pi sig_pi rho Delta (m_mu - m_pi) =
      force_pi sig_pi rho Delta m_mu - force_pi sig_pi rho Delta m_pi) ∧
    (k_a * force_pi sig_pi rho Delta (m_mu - m_pi) =
      (k_a * (rho * Delta * (m_mu - m_pi))) * (1 / sig_pi ^ 2)) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (k_c * rho * Delta * proj_V N phi w s) =
      ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (k_c * rho * Delta)) *
        proj_V N phi w s) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k_a * force_pi sig_pi rho Delta (m_mu - m_pi)) =
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k_a *
        (rho * Delta * (m_mu - m_pi))) * (1 / sig_pi ^ 2)) := by
  have hdirac :
      dirac_eval s
          (fun s1 => dirac_eval s_next
            (fun s2 => dirac_eval s (fun s3 => G s1 s2 s3))) =
        G s s_next s := by
    calc
      dirac_eval s
          (fun s1 => dirac_eval s_next
            (fun s2 => dirac_eval s (fun s3 => G s1 s2 s3)))
          = dirac_eval s (fun s3 => G s s_next s3) := by
              exact eq06_dirac_embedding_elimination
                (t1 := s)
                (t2 := fun _ : ℕ => s_next)
                (G := fun (y1 y2 : ℕ) =>
                  dirac_eval s (fun s3 => G y1 y2 s3))
      _ = G s s_next s := by
              rfl
  have hproj :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hscale :
      force_pi sig_pi rho Delta (m_mu - m_pi) =
        (rho * Delta * (m_mu - m_pi)) * (1 / sig_pi ^ 2) := by
    calc
      force_pi sig_pi rho Delta (m_mu - m_pi)
          = (rho * Delta * (m_mu - m_pi)) * (sig_pi ^ 2)⁻¹ := by
              unfold force_pi
              rw [div_eq_mul_inv]
      _ = (rho * Delta * (m_mu - m_pi)) * (1 / sig_pi ^ 2) := by
              rw [one_div]
  have hsplit :
      force_pi sig_pi rho Delta (m_mu - m_pi) =
        force_pi sig_pi rho Delta m_mu - force_pi sig_pi rho Delta m_pi := by
    unfold force_pi
    rw [← sub_div]
    have hnum :
        rho * Delta * (m_mu - m_pi) =
          rho * Delta * m_mu - rho * Delta * m_pi := by
      ring
    rw [hnum]
  have hactor :
      k_a * force_pi sig_pi rho Delta (m_mu - m_pi) =
        (k_a * (rho * Delta * (m_mu - m_pi))) * (1 / sig_pi ^ 2) := by
    calc
      k_a * force_pi sig_pi rho Delta (m_mu - m_pi)
          = k_a * ((rho * Delta * (m_mu - m_pi)) * (1 / sig_pi ^ 2)) := by
              rw [hscale]
      _ = (k_a * (rho * Delta * (m_mu - m_pi))) * (1 / sig_pi ^ 2) := by
              exact (mul_assoc k_a (rho * Delta * (m_mu - m_pi))
                (1 / sig_pi ^ 2)).symm
  have hwcouple :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (k_c * rho * Delta * proj_V N phi w s) =
        ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (k_c * rho * Delta)) *
          proj_V N phi w s := by
    exact (mul_assoc
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      (k_c * rho * Delta)
      (proj_V N phi w s)).symm
  have hpip :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (k_a * force_pi sig_pi rho Delta (m_mu - m_pi)) =
        ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k_a *
          (rho * Delta * (m_mu - m_pi))) * (1 / sig_pi ^ 2) := by
    rw [hscale]
    ring
  exact ⟨hdirac, hproj, hscale, hsplit, hactor, hwcouple, hpip⟩

end V0095Cert
