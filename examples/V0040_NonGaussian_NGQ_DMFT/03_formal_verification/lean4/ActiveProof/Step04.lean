import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step04_trace_36_term_expansion
    (Kphi Kpsi q1 q2 q3 q4 q5 q6 : ℝ) :
    -(1 / 2) * (Kphi * (q1 + q2 + q3) ^ 2 +
        Kpsi * (q4 + q5 + q6) ^ 2) =
      -(1 / 2) *
        (Kphi * q1 * q1 + Kphi * q1 * q2 + Kphi * q1 * q3 +
          Kphi * q2 * q1 + Kphi * q2 * q2 + Kphi * q2 * q3 +
          Kphi * q3 * q1 + Kphi * q3 * q2 + Kphi * q3 * q3 +
          0 * q1 * q4 + 0 * q1 * q5 + 0 * q1 * q6 +
          0 * q2 * q4 + 0 * q2 * q5 + 0 * q2 * q6 +
          0 * q3 * q4 + 0 * q3 * q5 + 0 * q3 * q6 +
          0 * q4 * q1 + 0 * q4 * q2 + 0 * q4 * q3 +
          0 * q5 * q1 + 0 * q5 * q2 + 0 * q5 * q3 +
          0 * q6 * q1 + 0 * q6 * q2 + 0 * q6 * q3 +
          Kpsi * q4 * q4 + Kpsi * q4 * q5 + Kpsi * q4 * q6 +
          Kpsi * q5 * q4 + Kpsi * q5 * q5 + Kpsi * q5 * q6 +
          Kpsi * q6 * q4 + Kpsi * q6 * q5 + Kpsi * q6 * q6) := by
  ring

end V0040Cert
