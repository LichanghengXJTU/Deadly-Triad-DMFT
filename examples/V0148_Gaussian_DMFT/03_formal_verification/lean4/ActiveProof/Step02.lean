import DMFTFoundations

noncomputable section

namespace V0148Cert

open DMFTFoundations

theorem v0148_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (P : Param4)
    (gamma eta_w eta_pi eta_f c_w c_pi c_eta : ℝ)
    (sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (kc ka iVal rhoVal DeltaVal R_act fCur fPrime phiVal psiVal : ℝ)
    (G : Vec → Vec → Vec → Vec → ℝ)
    (iB rhoB fCurB fPrimeB psiB : ℕ → ℝ)
    (hcw : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hcpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hceta : c_eta = eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    (dirac_eval P.p4_w
        (fun w1 =>
          dirac_eval P.p4_pi
            (fun tp =>
              dirac_eval P.p4_mu
                (fun tm =>
                  dirac_eval P.p4_aux (fun e => G w1 tp tm e)))) =
        G P.p4_w P.p4_pi P.p4_mu P.p4_aux) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((B : ℝ) * c_w = eta_w / Real.sqrt (N : ℝ)) ∧
    ((B : ℝ) * c_pi = eta_pi / Real.sqrt (M : ℝ)) ∧
    ((B : ℝ) * c_eta = eta_f / Real.sqrt (M : ℝ)) ∧
    ((B : ℝ) * c_w * (kc * rhoVal * DeltaVal * phiVal) =
        (eta_w / Real.sqrt (N : ℝ)) * (kc * rhoVal * DeltaVal * phiVal)) ∧
    ((B : ℝ) * c_pi * (ka * force_pi sig_pi rhoVal DeltaVal R_act * psiVal) =
        (eta_pi / Real.sqrt (M : ℝ)) *
          (ka * (rhoVal * DeltaVal * R_act / (sig_pi ^ 2)) * psiVal)) ∧
    ((B : ℝ) * c_eta *
          ((iVal + gamma * rhoVal * fCur - fPrime) * psiVal) =
        (eta_f / Real.sqrt (M : ℝ)) *
          ((iVal + gamma * rhoVal * fCur - fPrime) * psiVal)) ∧
    (sumN B (fun b =>
          c_eta * ((iB b + gamma * rhoB b * fCurB b - fPrimeB b) * psiB b)) =
        c_eta * sumN B (fun b =>
          (iB b + gamma * rhoB b * fCurB b - fPrimeB b) * psiB b)) ∧
    (iVal + gamma * rhoVal * fCur - fPrime =
        (iVal - fPrime) + gamma * rhoVal * fCur) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBreal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNreal)
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMreal)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBreal
  have hBcw : (B : ℝ) * c_w = eta_w / Real.sqrt (N : ℝ) := by
    rw [hcw]
    have hden : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 := mul_ne_zero hBne hNsqrt_ne
    field_simp [hden, hBne, hNsqrt_ne] <;> ring
  have hBcpi : (B : ℝ) * c_pi = eta_pi / Real.sqrt (M : ℝ) := by
    rw [hcpi]
    have hden : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 := mul_ne_zero hBne hMsqrt_ne
    field_simp [hden, hBne, hMsqrt_ne] <;> ring
  have hBceta : (B : ℝ) * c_eta = eta_f / Real.sqrt (M : ℝ) := by
    rw [hceta]
    have hden : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 := mul_ne_zero hBne hMsqrt_ne
    field_simp [hden, hBne, hMsqrt_ne] <;> ring
  have hdirac :
      dirac_eval P.p4_w
          (fun w1 =>
            dirac_eval P.p4_pi
              (fun tp =>
                dirac_eval P.p4_mu
                  (fun tm =>
                    dirac_eval P.p4_aux (fun e => G w1 tp tm e)))) =
        G P.p4_w P.p4_pi P.p4_mu P.p4_aux := by
    calc
      dirac_eval P.p4_w
          (fun w1 =>
            dirac_eval P.p4_pi
              (fun tp =>
                dirac_eval P.p4_mu
                  (fun tm =>
                    dirac_eval P.p4_aux (fun e => G w1 tp tm e))))
          = dirac_eval P.p4_pi
              (fun tp =>
                dirac_eval P.p4_mu
                  (fun tm =>
                    dirac_eval P.p4_aux (fun e => G P.p4_w tp tm e))) := by
            exact eq06_dirac_embedding_elimination
              P.p4_w
              (fun _ : Vec => P.p4_pi)
              (fun w1 tp =>
                dirac_eval P.p4_mu
                  (fun tm => dirac_eval P.p4_aux (fun e => G w1 tp tm e)))
      _ = dirac_eval P.p4_mu
            (fun tm =>
              dirac_eval P.p4_aux (fun e => G P.p4_w P.p4_pi tm e)) := by
            exact eq06_dirac_embedding_elimination
              P.p4_pi
              (fun _ : Vec => P.p4_mu)
              (fun tp tm =>
                dirac_eval P.p4_aux (fun e => G P.p4_w tp tm e))
      _ = G P.p4_w P.p4_pi P.p4_mu P.p4_aux := by rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  refine ⟨hdirac, htd, hBcw, hBcpi, hBceta, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBcw]
  · dsimp [force_pi]
    rw [hBcpi]
  · rw [hBceta]
  · exact sumN_scale_l B c_eta
      (fun b => (iB b + gamma * rhoB b * fCurB b - fPrimeB b) * psiB b)
  · ring

end V0148Cert
