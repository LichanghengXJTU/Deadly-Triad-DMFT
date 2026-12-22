import DMFTFoundations

noncomputable section

namespace V0007Cert

open DMFTFoundations

def Step07_phiT_mul (S N : ℕ) (a : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => a * sumN S (fun t => Phi t j * c t)

def Step07_phi_mul (S N : ℕ) (a : ℝ) (Phi : Mat) (w : Vec) : Vec :=
  fun s => a * sumN N (fun j => Phi s j * w j)

def Step07_K_mul (S : ℕ) (K : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => K s t * c t)

theorem v0007_step07_causal_saddle_reduction
  (Sdim N M : ℕ) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
  (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
  (w_R : Vec) (X Xhat : Param3)
  (Phi Psi : Mat) (rhoN rhoM : ℝ) (cw_n cpi_n : Vec)
  (hrhoN : rhoN * rhoN = inv_sN)
  (hrhoM : rhoM * rhoM = inv_sM) :
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
    -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
  S_collective_pair B_r OP0 L0 = 0 ∧
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
    -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
            LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
            LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
    (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
               kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
               2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
  Step07_phi_mul Sdim N rhoN Phi (Step07_phiT_mul Sdim N rhoN Phi cw_n) =
    Step07_K_mul Sdim (gram_from_Phi N inv_sN Phi) cw_n ∧
  Step07_phi_mul Sdim M rhoM Psi (Step07_phiT_mul Sdim M rhoM Psi cpi_n) =
    Step07_K_mul Sdim (gram_from_Phi M inv_sM Psi) cpi_n := by
  dsimp only
  have hproj : ∀ (D N : ℕ) (a inv : ℝ) (F : Mat) (c : Vec),
      a * a = inv →
      Step07_phi_mul D N a F (Step07_phiT_mul D N a F c) =
        Step07_K_mul D (gram_from_Phi N inv F) c := by
    intro D N a inv F c hinv
    funext s
    unfold Step07_phi_mul Step07_phiT_mul Step07_K_mul gram_from_Phi
    have h1 :
        (fun j => F s j * (a * sumN D (fun t => F t j * c t))) =
          (fun j => a * sumN D (fun t => F s j * (F t j * c t))) := by
      funext j
      rw [sumN_scale_l D (F s j) (fun t => F t j * c t)]
      ring
    rw [h1]
    rw [sumN_scale_l N a (fun j => sumN D (fun t => F s j * (F t j * c t)))]
    rw [← mul_assoc]
    rw [hinv]
    rw [sumN_comm N D (fun j t => F s j * (F t j * c t))]
    have hinner :
        (fun t => sumN N (fun j => F s j * (F t j * c t))) =
          (fun t => (sumN N (fun j => F s j * F t j)) * c t) := by
      funext t
      rw [show (fun j => F s j * (F t j * c t)) =
              (fun j => (F s j * F t j) * c t) by
            funext j
            ring]
      rw [sumN_scale_r N (c t) (fun j => F s j * F t j)]
    rw [hinner]
    rw [← sumN_scale_l D inv (fun t => (sumN N (fun j => F s j * F t j)) * c t)]
    apply sumN_ext
    intro t ht
    ring
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨htraj, hpair, hAC⟩
  have hpN :
      Step07_phi_mul Sdim N rhoN Phi (Step07_phiT_mul Sdim N rhoN Phi cw_n) =
        Step07_K_mul Sdim (gram_from_Phi N inv_sN Phi) cw_n :=
    hproj Sdim N rhoN inv_sN Phi cw_n hrhoN
  have hpM :
      Step07_phi_mul Sdim M rhoM Psi (Step07_phiT_mul Sdim M rhoM Psi cpi_n) =
        Step07_K_mul Sdim (gram_from_Phi M inv_sM Psi) cpi_n :=
    hproj Sdim M rhoM inv_sM Psi cpi_n hrhoM
  exact ⟨htraj, hpair, hAC, hpN, hpM⟩

end V0007Cert

end
