import DMFTFoundations

noncomputable section

namespace V0131Cert

open DMFTFoundations

theorem v0131_ngq_step05_trace_Q_parameters
    (B N M : ℕ) (hB : 0 < B)
    (kc ka a b Heta : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    let Qww := sumN B (fun j => (kc j) ^ 2 * (a j) ^ 2)
    let Qpipi := sumN B (fun j => (ka j) ^ 2 * (b j) ^ 2)
    let Qwpi := sumN B (fun j => (kc j * ka j) * (a j * b j))
    let Qetaeta := sumN B (fun j => (Heta j) ^ 2)
    let Qweta := sumN B (fun j => (kc j * a j) * Heta j)
    let Qpieta := sumN B (fun j => (ka j * b j) * Heta j)
    Qww + Qpipi + Qetaeta + 2 * Qwpi + 2 * Qweta + 2 * Qpieta
      = sumN B (fun j => (kc j * a j + ka j * b j + Heta j) ^ 2) := by
  dsimp only
  have _h38 := eq38_learned_4sector_coupled_second_moment_expansion
    eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
  have h_point :
      sumN B (fun j => (kc j * a j + ka j * b j + Heta j) ^ 2)
        = sumN B (fun j =>
            (kc j) ^ 2 * (a j) ^ 2
            + (ka j) ^ 2 * (b j) ^ 2
            + (Heta j) ^ 2
            + 2 * ((kc j * ka j) * (a j * b j))
            + 2 * ((kc j * a j) * Heta j)
            + 2 * ((ka j * b j) * Heta j)) := by
    apply sumN_ext
    intro j hj
    ring
  have h_split :
      sumN B (fun j =>
            (kc j) ^ 2 * (a j) ^ 2
            + (ka j) ^ 2 * (b j) ^ 2
            + (Heta j) ^ 2
            + 2 * ((kc j * ka j) * (a j * b j))
            + 2 * ((kc j * a j) * Heta j)
            + 2 * ((ka j * b j) * Heta j))
        = sumN B (fun j => (kc j) ^ 2 * (a j) ^ 2)
          + sumN B (fun j => (ka j) ^ 2 * (b j) ^ 2)
          + sumN B (fun j => (Heta j) ^ 2)
          + 2 * sumN B (fun j => (kc j * ka j) * (a j * b j))
          + 2 * sumN B (fun j => (kc j * a j) * Heta j)
          + 2 * sumN B (fun j => (ka j * b j) * Heta j) := by
    simp only [sumN_plus, sumN_scale_l]
  exact (h_point.trans h_split).symm

end V0131Cert
