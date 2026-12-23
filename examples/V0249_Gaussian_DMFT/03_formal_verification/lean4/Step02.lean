import DMFTFoundations

noncomputable section

namespace V0249Cert

open DMFTFoundations

def Step02_cw (N B : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (M B : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (M B : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_wRaw (kc rho Delta : ℝ) (phi : Vec) : Vec :=
  fun j => (kc * rho * Delta) * phi j

def Step02_wForceVec (N B : ℕ) (eta_w kc rho Delta : ℝ) (phi : Vec) : Vec :=
  fun j => Step02_cw N B eta_w * Step02_wRaw kc rho Delta phi j

def Step02_piRaw (sig_pi rho Delta R_act ka : ℝ) (psi : Vec) : Vec :=
  fun j => (force_pi sig_pi rho Delta R_act * ka) * psi j

def Step02_piForceVec (M B : ℕ) (eta_pi sig_pi rho Delta R_act ka : ℝ) (psi : Vec) : Vec :=
  fun j => Step02_cpi M B eta_pi * Step02_piRaw sig_pi rho Delta R_act ka psi j

def Step02_etaRaw (iState gamma rho fetaS fetaSp : ℝ) (psi : Vec) : Vec :=
  fun j => (iState + gamma * rho * fetaS - fetaSp) * psi j

def Step02_etaForceVec (M B : ℕ) (eta_f iState gamma rho fetaS fetaSp : ℝ) (psi : Vec) : Vec :=
  fun j => Step02_ceta M B eta_f * Step02_etaRaw iState gamma rho fetaS fetaSp psi j

theorem v0249_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (eta_w eta_pi eta_f sig_pi gamma rho Delta R_act kc ka : ℝ)
    (iState fetaS fetaSp : ℝ)
    (s s_next : ℕ)
    (phi : ℕ → Vec)
    (w w_R : Vec)
    (theta_w theta_pi theta_mu theta_eta psi_pi psi_eta : Vec) :
    (dirac_eval s (fun y1 =>
      dirac_eval s_next (fun _y2 =>
        proj_V N phi w_R y1 + gamma * proj_V N phi w s_next))
      = proj_V N phi w_R s + gamma * proj_V N phi w s_next)
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    ∧ (dot N (Step02_wForceVec N B eta_w kc rho Delta (phi s)) theta_w
      = Step02_cw N B eta_w * (kc * rho * Delta * dot N (phi s) theta_w))
    ∧ (dot M (Step02_piForceVec M B eta_pi sig_pi rho Delta R_act ka psi_pi) theta_pi
      = Step02_cpi M B eta_pi *
          ((rho * Delta * R_act / (sig_pi ^ 2)) * ka * dot M psi_pi theta_pi))
    ∧ (dot M (fun _ : ℕ => (0 : ℝ)) theta_mu = 0)
    ∧ (dot M (Step02_etaForceVec M B eta_f iState gamma rho fetaS fetaSp psi_eta) theta_eta
      = Step02_ceta M B eta_f *
          ((iState + gamma * rho * fetaS - fetaSp) * dot M psi_eta theta_eta)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) s (fun _ : ℕ => s_next)
      (fun y1 _y2 => proj_V N phi w_R y1 + gamma * proj_V N phi w s_next)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold Step02_wForceVec Step02_wRaw dot
    calc
      sumN N (fun j => (Step02_cw N B eta_w * ((kc * rho * Delta) * (phi s) j)) * theta_w j)
        = sumN N (fun j => Step02_cw N B eta_w *
            ((kc * rho * Delta) * ((phi s) j * theta_w j))) := by
          apply sumN_ext
          intro j hj
          calc
            (Step02_cw N B eta_w * ((kc * rho * Delta) * (phi s) j)) * theta_w j
              = Step02_cw N B eta_w * (((kc * rho * Delta) * (phi s) j) * theta_w j) := by
                  exact mul_assoc (Step02_cw N B eta_w) ((kc * rho * Delta) * (phi s) j) (theta_w j)
            _ = Step02_cw N B eta_w * ((kc * rho * Delta) * ((phi s) j * theta_w j)) := by
                  exact congrArg (fun x => Step02_cw N B eta_w * x)
                    (mul_assoc (kc * rho * Delta) (phi s j) (theta_w j))
      _ = Step02_cw N B eta_w *
            sumN N (fun j => (kc * rho * Delta) * ((phi s) j * theta_w j)) := by
          exact sumN_scale_l N (Step02_cw N B eta_w)
            (fun j => (kc * rho * Delta) * ((phi s) j * theta_w j))
      _ = Step02_cw N B eta_w *
            ((kc * rho * Delta) * sumN N (fun j => (phi s) j * theta_w j)) := by
          rw [sumN_scale_l N (kc * rho * Delta) (fun j => (phi s) j * theta_w j)]
  · unfold Step02_piForceVec Step02_piRaw force_pi dot
    calc
      sumN M (fun j => (Step02_cpi M B eta_pi *
            (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * psi_pi j)) * theta_pi j)
        = sumN M (fun j => Step02_cpi M B eta_pi *
            (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * (psi_pi j * theta_pi j))) := by
          apply sumN_ext
          intro j hj
          calc
            (Step02_cpi M B eta_pi * (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * psi_pi j)) * theta_pi j
              = Step02_cpi M B eta_pi * ((((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * psi_pi j) * theta_pi j) := by
                  exact mul_assoc (Step02_cpi M B eta_pi)
                    (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * psi_pi j) (theta_pi j)
            _ = Step02_cpi M B eta_pi *
                  (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * (psi_pi j * theta_pi j)) := by
                  exact congrArg (fun x => Step02_cpi M B eta_pi * x)
                    (mul_assoc ((rho * Delta * R_act / (sig_pi ^ 2)) * ka) (psi_pi j) (theta_pi j))
      _ = Step02_cpi M B eta_pi *
            sumN M (fun j => ((rho * Delta * R_act / (sig_pi ^ 2)) * ka) *
              (psi_pi j * theta_pi j)) := by
          exact sumN_scale_l M (Step02_cpi M B eta_pi)
            (fun j => ((rho * Delta * R_act / (sig_pi ^ 2)) * ka) * (psi_pi j * theta_pi j))
      _ = Step02_cpi M B eta_pi *
            (((rho * Delta * R_act / (sig_pi ^ 2)) * ka) *
              sumN M (fun j => psi_pi j * theta_pi j)) := by
          rw [sumN_scale_l M ((rho * Delta * R_act / (sig_pi ^ 2)) * ka)
            (fun j => psi_pi j * theta_pi j)]
  · exact dot_zero_l M theta_mu
  · unfold Step02_etaForceVec Step02_etaRaw dot
    calc
      sumN M (fun j => (Step02_ceta M B eta_f *
            ((iState + gamma * rho * fetaS - fetaSp) * psi_eta j)) * theta_eta j)
        = sumN M (fun j => Step02_ceta M B eta_f *
            ((iState + gamma * rho * fetaS - fetaSp) * (psi_eta j * theta_eta j))) := by
          apply sumN_ext
          intro j hj
          calc
            (Step02_ceta M B eta_f * ((iState + gamma * rho * fetaS - fetaSp) * psi_eta j)) * theta_eta j
              = Step02_ceta M B eta_f * (((iState + gamma * rho * fetaS - fetaSp) * psi_eta j) * theta_eta j) := by
                  exact mul_assoc (Step02_ceta M B eta_f)
                    ((iState + gamma * rho * fetaS - fetaSp) * psi_eta j) (theta_eta j)
            _ = Step02_ceta M B eta_f *
                  ((iState + gamma * rho * fetaS - fetaSp) * (psi_eta j * theta_eta j)) := by
                  exact congrArg (fun x => Step02_ceta M B eta_f * x)
                    (mul_assoc (iState + gamma * rho * fetaS - fetaSp) (psi_eta j) (theta_eta j))
      _ = Step02_ceta M B eta_f *
            sumN M (fun j => (iState + gamma * rho * fetaS - fetaSp) *
              (psi_eta j * theta_eta j)) := by
          exact sumN_scale_l M (Step02_ceta M B eta_f)
            (fun j => (iState + gamma * rho * fetaS - fetaSp) * (psi_eta j * theta_eta j))
      _ = Step02_ceta M B eta_f *
            ((iState + gamma * rho * fetaS - fetaSp) *
              sumN M (fun j => psi_eta j * theta_eta j)) := by
          rw [sumN_scale_l M (iState + gamma * rho * fetaS - fetaSp)
            (fun j => psi_eta j * theta_eta j)]

end V0249Cert

end
