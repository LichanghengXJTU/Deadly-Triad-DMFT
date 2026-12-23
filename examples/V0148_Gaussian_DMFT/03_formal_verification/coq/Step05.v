From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0148_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R)
    (K11 K12 K22 K13 K23 K33 kc_b ka_b Gw Gp eps_f_b : R),
  sig_pi2 <> 0 ->
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
        - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
  /\
  (let Fq := fun i : nat =>
       match i with
       | O => kc_b * Gw
       | S O => ka_b * Gp
       | _ => eps_f_b
       end in
   let Kmat := fun i : nat => fun j : nat =>
       match i with
       | O => match j with
              | O => K11
              | S O => K12
              | S (S O) => K13
              | _ => 0
              end
       | S O => match j with
                | O => K12
                | S O => K22
                | S (S O) => K23
                | _ => 0
                end
       | S (S O) => match j with
                    | O => K13
                    | S O => K23
                    | S (S O) => K33
                    | _ => 0
                    end
       | _ => 0
       end in
   sumN 3 (fun i : nat => Fq i * sumN 3 (fun j : nat => Kmat i j * Fq j)) =
     K11 * (kc_b ^ 2 * Gw ^ 2)
     + 2 * K12 * (kc_b * ka_b * Gw * Gp)
     + K22 * (ka_b ^ 2 * Gp ^ 2)
     + 2 * K13 * (kc_b * Gw * eps_f_b)
     + 2 * K23 * (ka_b * Gp * eps_f_b)
     + K33 * (eps_f_b ^ 2))
  /\
  (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
   let h_w := eta_w * kc_v * rho * delta in
   let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
   let h_eta := eta_f * eps_f in
   (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
   (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) /\
   (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp K11 K12 K22 K13 K23 K33 kc_b ka_b Gw Gp eps_f_b Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - simpl; ring.
  - exact (eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig).
Qed.
