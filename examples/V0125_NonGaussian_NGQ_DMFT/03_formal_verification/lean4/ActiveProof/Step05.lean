import DMFTFoundations

noncomputable section

namespace V0125Cert

open DMFTFoundations

def Step05_kc (eta_w : ℝ) (kc_v rho Delta : ℕ → ℝ) (b : ℕ) : ℝ :=
  eta_w * kc_v b * rho b * Delta b

def Step05_ka (eta_pi sig_pi2 : ℝ) (ka_v rho Delta R : ℕ → ℝ) (b : ℕ) : ℝ :=
  (eta_pi / sig_pi2) * ka_v b * rho b * Delta b * R b

def Step05_Q (B : ℕ) (K : Mat) (u v : ℕ → ℝ) : ℝ :=
  (1 / ((B : ℝ) * (B : ℝ))) *
    sumN B (fun i => sumN B (fun j => K i j * u i * v j))

theorem v0125_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi2 : ℝ) (hsigma : sig_pi2 ≠ 0)
    (kc_v ka_v rho Delta R : ℕ → ℝ) (K : Mat) :
    (Step05_Q B K (Step05_kc eta_w kc_v rho Delta) (Step05_kc eta_w kc_v rho Delta)
      = (1 / ((B : ℝ) * (B : ℝ))) *
          sumN B (fun i => Step05_kc eta_w kc_v rho Delta i *
            sumN B (fun j => K i j * Step05_kc eta_w kc_v rho Delta j))) ∧
    (Step05_Q B K (Step05_ka eta_pi sig_pi2 ka_v rho Delta R) (Step05_ka eta_pi sig_pi2 ka_v rho Delta R)
      = (1 / ((B : ℝ) * (B : ℝ))) *
          sumN B (fun i => Step05_ka eta_pi sig_pi2 ka_v rho Delta R i *
            sumN B (fun j => K i j * Step05_ka eta_pi sig_pi2 ka_v rho Delta R j))) ∧
    (Step05_Q B K (Step05_kc eta_w kc_v rho Delta) (Step05_ka eta_pi sig_pi2 ka_v rho Delta R)
      = (1 / ((B : ℝ) * (B : ℝ))) *
          sumN B (fun i => Step05_kc eta_w kc_v rho Delta i *
            sumN B (fun j => K i j * Step05_ka eta_pi sig_pi2 ka_v rho Delta R j))) := by
  have _eq38 := eq38_learned_4sector_coupled_second_moment_expansion
    eta_w eta_pi 1 sig_pi2 (kc_v 0) (ka_v 0) (rho 0) (Delta 0) (R 0) 0 0 0 0 hsigma
  have hfactor : ∀ (u v : ℕ → ℝ),
      sumN B (fun i => sumN B (fun j => K i j * u i * v j))
        = sumN B (fun i => u i * sumN B (fun j => K i j * v j)) := by
    intro u v
    apply sumN_ext
    intro i hi
    rw [← sumN_scale_l B (u i) (fun j => K i j * v j)]
    apply sumN_ext
    intro j hj
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [Step05_Q] using
      congrArg (fun x : ℝ => (1 / ((B : ℝ) * (B : ℝ))) * x)
        (hfactor (Step05_kc eta_w kc_v rho Delta)
          (Step05_kc eta_w kc_v rho Delta))
  · simpa [Step05_Q] using
      congrArg (fun x : ℝ => (1 / ((B : ℝ) * (B : ℝ))) * x)
        (hfactor (Step05_ka eta_pi sig_pi2 ka_v rho Delta R)
          (Step05_ka eta_pi sig_pi2 ka_v rho Delta R))
  · simpa [Step05_Q] using
      congrArg (fun x : ℝ => (1 / ((B : ℝ) * (B : ℝ))) * x)
        (hfactor (Step05_kc eta_w kc_v rho Delta)
          (Step05_ka eta_pi sig_pi2 ka_v rho Delta R))

end V0125Cert
