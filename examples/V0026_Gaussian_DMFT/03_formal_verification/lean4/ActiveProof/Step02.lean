import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

theorem v0026_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma c_w c_pi c_eta kc rho Delta R sigpi feta fetap inext psisp psis eta_n cmu Fmu phis : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (t4 : ℕ → ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 =>
          dirac_eval (t4 y1 y2 y3) (fun y4 => H y1 y2 y3 y4)))) =
      H t1 (t2 t1) (t3 t1 (t2 t1)) (t4 t1 (t2 t1) (t3 t1 (t2 t1)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (inext + gamma * rho * feta - fetap =
      (inext - fetap) + gamma * rho * feta) ∧
    ((Real.sqrt (B : ℝ) * c_w) * kc * rho * Delta * phis +
        c_pi * (1 + eta_n * psis / Real.sqrt (M : ℝ)) * rho * Delta * R * psis / sigpi ^ 2 +
        c_eta * (inext + gamma * rho * (1 + eta_n * psis / Real.sqrt (M : ℝ)) - fetap) * psisp +
        cmu * Fmu =
      (Real.sqrt (B : ℝ) * c_w) * kc * rho * Delta * phis +
        c_pi * (1 + eta_n * psis / Real.sqrt (M : ℝ)) * rho * Delta * R * psis / sigpi ^ 2 +
        c_eta * (inext * psisp + gamma * rho * (1 + eta_n * psis / Real.sqrt (M : ℝ)) * psisp - fetap * psisp) +
        cmu * Fmu) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 =>
            dirac_eval (t4 y1 y2 y3) (fun y4 => H y1 y2 y3 y4))))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 =>
              dirac_eval (t4 t1 (t2 t1) y3) (fun y4 => H t1 (t2 t1) y3 y4)) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 =>
                dirac_eval (t4 y1 y2 y3) (fun y4 => H y1 y2 y3 y4)))
      _ = H t1 (t2 t1) (t3 t1 (t2 t1)) (t4 t1 (t2 t1) (t3 t1 (t2 t1))) := by
            exact eq06_dirac_embedding_elimination (t3 t1 (t2 t1)) (t4 t1 (t2 t1))
              (fun y3 y4 => H t1 (t2 t1) y3 y4)
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · ring
      · ring

end V0026Cert
