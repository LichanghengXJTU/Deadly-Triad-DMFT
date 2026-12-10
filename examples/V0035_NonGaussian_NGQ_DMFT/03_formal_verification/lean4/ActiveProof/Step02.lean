import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step02_dirac_and_kesten_step
    (sig_pi rho Delta R_act F_tr gamma i_t F_cur : ℝ) :
    (F_tr * (rho * Delta) - ((F_tr * rho) * Delta)
      + sig_pi ^ 2 *
          (F_tr * (rho * Delta * (R_act / sig_pi ^ 2))
            - ((F_tr * rho) * Delta) * (R_act / sig_pi ^ 2))
      + ((i_t + gamma * rho * F_cur) ^ 2
          - (i_t ^ 2 + 2 * gamma * i_t * rho * F_cur
              + gamma ^ 2 * rho ^ 2 * F_cur ^ 2))) = 0 := by
  simp only [div_eq_mul_inv]
  ring

end V0035Cert

end
