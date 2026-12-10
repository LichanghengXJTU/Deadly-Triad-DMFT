import DMFTFoundations

noncomputable section
namespace V0034Cert
open DMFTFoundations

theorem v0034_ngq_step04_trace_36_term_expansion
    (Kstar J1 J2 J3 J4 J5 J6 : ℝ) :
    (1 / 2 : ℝ) * Kstar * (J1 + J2 + J3 + J4 + J5 + J6) ^ 2 =
      (1 / 2 : ℝ) * Kstar *
        (J1 * J1 + J1 * J2 + J1 * J3 + J1 * J4 + J1 * J5 + J1 * J6 +
         J2 * J1 + J2 * J2 + J2 * J3 + J2 * J4 + J2 * J5 + J2 * J6 +
         J3 * J1 + J3 * J2 + J3 * J3 + J3 * J4 + J3 * J5 + J3 * J6 +
         J4 * J1 + J4 * J2 + J4 * J3 + J4 * J4 + J4 * J5 + J4 * J6 +
         J5 * J1 + J5 * J2 + J5 * J3 + J5 * J4 + J5 * J5 + J5 * J6 +
         J6 * J1 + J6 * J2 + J6 * J3 + J6 * J4 + J6 * J5 + J6 * J6) := by
  ring

end V0034Cert
end
