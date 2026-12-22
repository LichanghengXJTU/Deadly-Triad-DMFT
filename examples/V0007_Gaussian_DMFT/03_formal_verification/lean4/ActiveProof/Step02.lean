import DMFTFoundations

noncomputable section

namespace V0007Cert

open DMFTFoundations

theorem v0007_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (sig_pi gamma : ℝ)
    (phi : ℕ → Vec) (w w_R v : Vec) (s s_next : ℕ)
    (Delta tau rho R_act c_w c_pi k_c k_a : ℝ)
    (G : ℝ → ℝ → ℝ) (hsig : sig_pi ≠ 0) :
    (dirac_eval Delta (fun y1 : ℝ => dirac_eval tau (fun y2 : ℝ => G y1 y2)) = G Delta tau) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (dot N (fun j => c_w * k_c * rho * Delta * (phi s) j) v =
      c_w * k_c * rho * Delta * dot N (phi s) v) ∧
    (c_pi * k_a * force_pi sig_pi rho Delta R_act =
      (c_pi * k_a * rho * Delta * R_act) / (sig_pi ^ 2)) ∧
    (dot M (fun _ => (0 : ℝ)) v = 0) := by
  constructor
  · simpa using
      (eq06_dirac_embedding_elimination Delta (fun _ : ℝ => tau)
        (fun y1 y2 => G y1 y2))
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · exact dot_scale_l N (c_w * k_c * rho * Delta) (phi s) v
  constructor
  · have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hsig2]
    ring
  · exact dot_zero_l M v

end V0007Cert
