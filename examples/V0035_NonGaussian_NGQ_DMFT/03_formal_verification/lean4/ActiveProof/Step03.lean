import DMFTFoundations

noncomputable section
namespace V0035Cert
open DMFTFoundations

private def step03_wTerm
    (what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  what n * (wnext n - w n)
    + whatpi n * (theta_pi_next n - theta_pi n)
    + whatmu n * (theta_mu_next n - theta_mu n)

private def step03_kTerm
    (Fhat Dhat tauhat F Fnext inext rho Delta r tau : ℕ → ℕ → ℝ)
    (gamma bpi bmu : ℝ) (n b : ℕ) : ℝ :=
  Fhat n b * (Fnext n b - inext n b - gamma * rho n b * F n b)
    + Dhat n b * (Delta n b - r n b)
    + tauhat n b * (tau n b - bpi + bmu)

private def step03_jTerm
    (N M B : ℕ) (gamma eta_w eta_pi : ℝ)
    (Dhat tauhat Fcurw Fcurpi : ℕ → ℕ → ℝ)
    (w what theta_pi theta_mu whatpi : ℕ → ℝ)
    (phiv phipv psiv : ℕ → ℕ → ℝ) (n b : ℕ) : ℝ :=
  (Dhat n b * w n
      - eta_w * Fcurw n b * what n / ((B : ℝ) * Real.sqrt (N : ℝ))) * phiv n b
    + ((-gamma) * Dhat n b * w n) * phipv n b
    + ((-eta_pi) * Fcurpi n b * whatpi n / ((B : ℝ) * Real.sqrt (M : ℝ))
        + tauhat n b * (theta_mu n - theta_pi n) / Real.sqrt (M : ℝ)) * psiv n b

theorem v0035_ngq_step03_fourier_trace_split
    (N M B L : ℕ)
    (gamma eta_w eta_pi bpi bmu : ℝ)
    (what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next : ℕ → ℝ)
    (Fhat Dhat tauhat F Fnext inext rho Fcurw Fcurpi Delta r tau
      phiv phipv psiv : ℕ → ℕ → ℝ) :
    sumN L (fun n =>
        step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
      + sumN L (fun n => sumN B (fun b =>
          step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b
          + step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
              w what theta_pi theta_mu whatpi phiv phipv psiv n b))
      =
    (sumN L (fun n =>
        step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
      + sumN L (fun n => sumN B (fun b =>
          step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b)))
      + sumN L (fun n => sumN B (fun b =>
          step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
              w what theta_pi theta_mu whatpi phiv phipv psiv n b)) := by
  calc
    sumN L (fun n =>
        step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
      + sumN L (fun n => sumN B (fun b =>
          step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b
          + step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
              w what theta_pi theta_mu whatpi phiv phipv psiv n b))
        = sumN L (fun n =>
            step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
          + sumN L (fun n =>
              sumN B (fun b =>
                  step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b)
                + sumN B (fun b =>
                  step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
                    w what theta_pi theta_mu whatpi phiv phipv psiv n b)) := by
          congr 1
          apply sumN_ext
          intro n hn
          simpa only [sumN_plus]
    _ = sumN L (fun n =>
            step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
          + (sumN L (fun n => sumN B (fun b =>
                step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b))
             + sumN L (fun n => sumN B (fun b =>
                step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
                  w what theta_pi theta_mu whatpi phiv phipv psiv n b))) := by
          simpa only [sumN_plus]
    _ = (sumN L (fun n =>
            step03_wTerm what whatpi whatmu w wnext theta_pi theta_pi_next theta_mu theta_mu_next n)
          + sumN L (fun n => sumN B (fun b =>
              step03_kTerm Fhat Dhat tauhat F Fnext inext rho Delta r tau gamma bpi bmu n b)))
          + sumN L (fun n => sumN B (fun b =>
              step03_jTerm N M B gamma eta_w eta_pi Dhat tauhat Fcurw Fcurpi
                w what theta_pi theta_mu whatpi phiv phipv psiv n b)) := by
          ring

end V0035Cert
end
