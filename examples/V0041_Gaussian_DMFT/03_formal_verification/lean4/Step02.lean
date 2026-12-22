import DMFTFoundations

noncomputable section

namespace V0041Cert

open DMFTFoundations

theorem v0041_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act istep etaw etapi : ℝ)
    (w w_R : Vec)
    (theta_pi theta_mu theta_mu_next eta eta_next : Vec)
    (psi psi_next : Vec)
    (Phi : ℕ → Vec) (s s_next : ℕ)
    (hB : (0 : ℝ) < (B : ℝ))
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ)) :
    (dirac_eval w_R (fun w' =>
        dirac_eval theta_mu_next (fun mu' =>
          dot N (fun j => w' j - w j) (Phi s) +
          dot M (fun j => mu' j - theta_mu j) (Phi s_next))) =
      dot N (fun j => w_R j - w j) (Phi s) +
        dot M (fun j => theta_mu_next j - theta_mu j) (Phi s_next))
    ∧
    (proj_V N Phi w_R s + gamma * proj_V N Phi w s_next - proj_V N Phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (Phi s) +
          gamma * dot N w (Phi s_next)))
    ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2))
    ∧
    (istep + gamma * rho * (1 + dot M eta psi / Real.sqrt (M : ℝ)) -
        (1 + dot M eta_next psi_next / Real.sqrt (M : ℝ)) =
      (istep + gamma * rho - 1) +
          gamma * rho * (dot M eta psi / Real.sqrt (M : ℝ)) -
        dot M eta_next psi_next / Real.sqrt (M : ℝ)) := by
  have hdirac :
      dirac_eval w_R (fun w' =>
        dirac_eval theta_mu_next (fun mu' =>
          dot N (fun j => w' j - w j) (Phi s) +
          dot M (fun j => mu' j - theta_mu j) (Phi s_next))) =
      dot N (fun j => w_R j - w j) (Phi s) +
        dot M (fun j => theta_mu_next j - theta_mu j) (Phi s_next) :=
    eq06_dirac_embedding_elimination
      w_R
      (fun _ : Vec => theta_mu_next)
      (fun (w' : Vec) (mu' : Vec) =>
        dot N (fun j => w' j - w j) (Phi s) +
        dot M (fun j => mu' j - theta_mu j) (Phi s_next))
  have htd :
      proj_V N Phi w_R s + gamma * proj_V N Phi w s_next - proj_V N Phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (Phi s) +
          gamma * dot N w (Phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma Phi w w_R s s_next
  have hforce :
      force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    rw [div_eq_mul_inv, one_div]
  have hetaRes :
      istep + gamma * rho * (1 + dot M eta psi / Real.sqrt (M : ℝ)) -
        (1 + dot M eta_next psi_next / Real.sqrt (M : ℝ)) =
      (istep + gamma * rho - 1) +
          gamma * rho * (dot M eta psi / Real.sqrt (M : ℝ)) -
        dot M eta_next psi_next / Real.sqrt (M : ℝ) := by
    rw [div_eq_mul_inv]
    ring_nf
  exact ⟨hdirac, htd, hforce, hetaRes⟩

end V0041Cert
