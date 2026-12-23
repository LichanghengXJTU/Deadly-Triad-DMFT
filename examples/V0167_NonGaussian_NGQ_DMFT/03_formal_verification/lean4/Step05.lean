import DMFTFoundations

noncomputable section

namespace V0167Cert

open DMFTFoundations

def step05_dw (F rho Delta : Vec) : Vec :=
  fun b => F b * rho b * Delta b

def step05_dp (sig_pi2 : ℝ) (F rho Delta R : Vec) : Vec :=
  fun b => F b * rho b * Delta b * R b / sig_pi2

def step05_Qww_block (B : ℕ) (kc : ℝ) (dw : Vec) : ℝ :=
  (1 / (B : ℝ)) * dot B (fun b => kc * dw b) (fun b => kc * dw b)

def step05_Qpp_block (B : ℕ) (ka : ℝ) (dp : Vec) : ℝ :=
  (1 / (B : ℝ)) * dot B (fun b => ka * dp b) (fun b => ka * dp b)

def step05_Qwp_block (B : ℕ) (kc ka : ℝ) (dw dp : Vec) : ℝ :=
  (1 / (B : ℝ)) * dot B (fun b => kc * dw b) (fun b => ka * dp b)

def step05_Qww_direct (B : ℕ) (kc : ℝ) (dw : Vec) : ℝ :=
  (kc ^ 2 / (B : ℝ)) * sumN B (fun b => dw b * dw b)

def step05_Qpp_direct (B : ℕ) (ka : ℝ) (dp : Vec) : ℝ :=
  (ka ^ 2 / (B : ℝ)) * sumN B (fun b => dp b * dp b)

def step05_Qwp_direct (B : ℕ) (kc ka : ℝ) (dw dp : Vec) : ℝ :=
  (kc * ka / (B : ℝ)) * sumN B (fun b => dw b * dp b)

theorem v0167_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B) (kc ka sig_pi2 : ℝ) (h_sig : sig_pi2 ≠ 0)
    (F rho Delta R : Vec) (X : Param3) :
    step05_Qww_block B kc (step05_dw F rho Delta) =
      step05_Qww_direct B kc (step05_dw F rho Delta) ∧
    step05_Qpp_block B ka (step05_dp sig_pi2 F rho Delta R) =
      step05_Qpp_direct B ka (step05_dp sig_pi2 F rho Delta R) ∧
    step05_Qwp_block B kc ka (step05_dw F rho Delta) (step05_dp sig_pi2 F rho Delta R) =
      step05_Qwp_direct B kc ka (step05_dw F rho Delta) (step05_dp sig_pi2 F rho Delta R) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold step05_Qww_block step05_Qww_direct dot step05_dw
    rw [sumN_ext B
      (fun j => (kc * (F j * rho j * Delta j)) * (kc * (F j * rho j * Delta j)))
      (fun j => kc ^ 2 * ((F j * rho j * Delta j) * (F j * rho j * Delta j)))
      (by intro j hj; ring)]
    rw [sumN_scale_l B (kc ^ 2)
      (fun j => (F j * rho j * Delta j) * (F j * rho j * Delta j))]
    ring
  · unfold step05_Qpp_block step05_Qpp_direct dot step05_dp
    rw [sumN_ext B
      (fun j => (ka * (F j * rho j * Delta j * R j / sig_pi2)) *
        (ka * (F j * rho j * Delta j * R j / sig_pi2)))
      (fun j => ka ^ 2 *
        ((F j * rho j * Delta j * R j / sig_pi2) *
          (F j * rho j * Delta j * R j / sig_pi2)))
      (by intro j hj; ring)]
    rw [sumN_scale_l B (ka ^ 2)
      (fun j => (F j * rho j * Delta j * R j / sig_pi2) *
        (F j * rho j * Delta j * R j / sig_pi2))]
    ring
  · unfold step05_Qwp_block step05_Qwp_direct dot step05_dw step05_dp
    rw [sumN_ext B
      (fun j => (kc * (F j * rho j * Delta j)) *
        (ka * (F j * rho j * Delta j * R j / sig_pi2)))
      (fun j => (kc * ka) *
        ((F j * rho j * Delta j) *
          (F j * rho j * Delta j * R j / sig_pi2)))
      (by intro j hj; ring)]
    rw [sumN_scale_l B (kc * ka)
      (fun j => (F j * rho j * Delta j) *
        (F j * rho j * Delta j * R j / sig_pi2))]
    ring

end V0167Cert
