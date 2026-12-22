import DMFTFoundations

noncomputable section

namespace V0054Cert

open DMFTFoundations

def Step02_wres
    (N B : ℕ) (cw kc rho Delta : ℝ)
    (phi : ℕ → Vec) (w : Vec) (sb : ℕ → ℕ)
    (theta_w_next theta_w_prev : ℝ) : ℝ :=
  theta_w_next - theta_w_prev -
    cw * sumN B (fun b => kc * rho * Delta * proj_V N phi w (sb b))

def Step02_pires
    (M B : ℕ) (cp ka sig_pi rho Delta R_act : ℝ)
    (psi : ℕ → Vec) (theta_pi : Vec) (sb : ℕ → ℕ)
    (theta_pi_next theta_pi_prev : ℝ) : ℝ :=
  theta_pi_next - theta_pi_prev -
    cp * sumN B (fun b =>
      ka * force_pi sig_pi rho Delta R_act * proj_V M psi theta_pi (sb b))

def Step02_mures (theta_mu_next theta_mu_prev : ℝ) : ℝ :=
  theta_mu_next - theta_mu_prev

theorem v0054_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (P : Param3)
    (phi psi : ℕ → Vec)
    (w_R : Vec)
    (sb : ℕ → ℕ)
    (s s_next : ℕ)
    (gamma sig_pi sig_mu xi rho Delta R_act kc ka : ℝ)
    (theta_w_next theta_w_prev theta_pi_next theta_pi_prev theta_mu_next theta_mu_prev : ℝ)
    (cw cp kw kp sB : ℝ)
    (G : ℝ → ℝ → ℝ → ℝ)
    (hB_sq : sB * sB = (B : ℝ))
    (hkw : kw = sB * cw)
    (hkp : kp = sB * cp) :
    (dirac_eval
        (Step02_wres N B cw kc rho Delta phi P.p_w sb theta_w_next theta_w_prev)
        (fun yw =>
          dirac_eval
            (Step02_pires M B cp ka sig_pi rho Delta R_act psi P.p_pi sb theta_pi_next theta_pi_prev)
            (fun ypi =>
              dirac_eval (Step02_mures theta_mu_next theta_mu_prev)
                (fun ymu => G yw ypi ymu)))
      = G
          (Step02_wres N B cw kc rho Delta phi P.p_w sb theta_w_next theta_w_prev)
          (Step02_pires M B cp ka sig_pi rho Delta R_act psi P.p_pi sb theta_pi_next theta_pi_prev)
          (Step02_mures theta_mu_next theta_mu_prev))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next)))
    ∧ (dot M (fun j => (ka * force_pi sig_pi rho Delta R_act) * P.p_pi j) (psi s) =
        (ka * rho * Delta * R_act / sig_pi ^ 2) * dot M P.p_pi (psi s))
    ∧ (cw * ((B : ℝ) *
          (kc * rho * Delta * proj_V N phi P.p_w s)) =
        kw * (sB * (kc * rho * Delta * proj_V N phi P.p_w s)))
    ∧ (cp * ((B : ℝ) *
          (ka * force_pi sig_pi rho Delta R_act * proj_V M psi P.p_pi s)) =
        kp * (sB *
          (ka * force_pi sig_pi rho Delta R_act * proj_V M psi P.p_pi s)))
    ∧ (proj_V M psi (fun j => P.p_mu j - P.p_pi j) s + sig_mu * xi =
        proj_V M psi P.p_mu s + sig_mu * xi - proj_V M psi P.p_pi s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · rw [dot_scale_l M (ka * force_pi sig_pi rho Delta R_act) P.p_pi (psi s)]
    unfold force_pi
    ring
  · rw [hkw, ← hB_sq]
    ring
  · rw [hkp, ← hB_sq]
    ring
  · unfold proj_V
    rw [dot_sub_l M P.p_mu P.p_pi (psi s)]
    ring

end V0054Cert
