import DMFTFoundations

noncomputable section

namespace V0046Cert

open DMFTFoundations

theorem v0046_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 Y4 : Type}
    (t1 : Y1)
    (t2 : Y1 → Y2)
    (t3 : Y1 → Y2 → Y3)
    (t4 : Y1 → Y2 → Y3 → Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ)
    (gamma sig_pi etaw etap etaf : ℝ)
    (phi : ℕ → Vec)
    (w_R : Vec)
    (s s_next : ℕ)
    (Phi : Param4)
    (rho_q Delta_q R_q feta_q fetanp_q i_q phi_q psi_q psip_q : ℕ → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hBs : Real.sqrt (B : ℝ) ≠ 0)
    (hNs : Real.sqrt (N : ℝ) ≠ 0)
    (hMs : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1
      (fun y1 =>
        dirac_eval (t2 y1)
          (fun y2 =>
            dirac_eval (t3 y1 y2)
              (fun y3 =>
                dirac_eval (t4 y1 y2 y3)
                  (fun y4 => G y1 y2 y3 y4))))
      = G t1 (t2 t1) (t3 t1 (t2 t1))
          (t4 t1 (t2 t1) (t3 t1 (t2 t1))))
    ∧
    (proj_V N phi w_R s
        + gamma * proj_V N phi Phi.p4_w s_next
        - proj_V N phi Phi.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - Phi.p4_w j) (phi s)
            + gamma * dot N Phi.p4_w (phi s_next)))
    ∧
    ((etap / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          feta_q 0 *
          force_pi sig_pi (rho_q 0) (Delta_q 0) (R_q 0)
      = (etap / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
          rho_q 0 * Delta_q 0 * R_q 0 * feta_q 0)
    ∧
    (sumN B
        (fun b =>
          (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
              rho_q b * Delta_q b * phi_q b
            + (etap / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                feta_q b *
                force_pi sig_pi (rho_q b) (Delta_q b) (R_q b) *
                psi_q b
            + 0
            + (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                (i_q b + gamma * rho_q b * feta_q b - fetanp_q b) *
                psip_q b)
      =
      sumN B
        (fun b =>
          (Real.sqrt (B : ℝ) *
                (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) /
              Real.sqrt (B : ℝ)) *
              rho_q b * Delta_q b * phi_q b
            + (etap / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
                rho_q b * Delta_q b * R_q b * feta_q b * psi_q b
            + 0
            + (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                ((i_q b - fetanp_q b) +
                  gamma * rho_q b * feta_q b) *
                psip_q b)) := by
  constructor
  · rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi Phi.p4_w w_R s s_next
  constructor
  · dsimp only [force_pi]
    field_simp [hB, hMs, hsig]
    ring
  · apply sumN_ext
    intro b hb
    dsimp only [force_pi]
    field_simp [hB, hBs, hNs, hMs, hsig]
    ring

end V0046Cert
