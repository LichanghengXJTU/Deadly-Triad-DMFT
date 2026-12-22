import DMFTFoundations

noncomputable section

namespace V0005Cert

open DMFTFoundations

theorem v0005_step02_dirac_embedding_and_td_decomp
    (N : ℕ) (gamma sig_pi sig_mu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (tau0 delta0 wNext piNext muNext : ℝ)
    (rho deltaF R_act xi_val : ℝ)
    (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsig_pi : sig_pi ≠ 0) :
    (dirac_eval tau0 (fun y1 =>
       dirac_eval delta0 (fun y2 =>
         dirac_eval wNext (fun y3 =>
           dirac_eval piNext (fun y4 =>
             dirac_eval muNext (fun y5 =>
               G y1 y2 y3 y4 y5))))) =
       G tau0 delta0 wNext piNext muNext) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       (Real.sqrt (N : ℝ))⁻¹ *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sig_pi ^ 2 * force_pi sig_pi rho deltaF R_act = rho * deltaF * R_act) ∧
    (force_pi sig_pi rho deltaF (tau0 + sig_mu * xi_val) =
       force_pi sig_pi rho deltaF tau0 + force_pi sig_pi rho deltaF (sig_mu * xi_val)) := by
  constructor
  · simpa only [dirac_eval] using
      eq06_dirac_embedding_elimination tau0 (fun (_ : ℝ) => delta0)
        (fun y1 y2 =>
          dirac_eval wNext (fun y3 =>
            dirac_eval piNext (fun y4 =>
              dirac_eval muNext (fun y5 => G y1 y2 y3 y4 y5))))
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
        field_simp [force_pi, hsq] <;> ring
      · simp only [force_pi, div_eq_mul_inv]
        ring

end V0005Cert

end
