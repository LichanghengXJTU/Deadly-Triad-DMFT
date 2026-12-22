From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0105_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (gamma : R)
         (phi psi : nat -> Vec)
         (w w_R : Vec)
         (s s_next : nat)
         (x_n : Param4)
         (c_w c_pi c_eta : R)
         (kc ka rho Delta R_act sig_pi i_n f_next : R),
    0 < INR N ->
    0 < INR M ->
    (dirac_eval (p4_w x_n)
       (fun y1 : Vec =>
          dirac_eval s_next (fun y2 : nat => dot N y1 (phi y2)))
       = dot N (p4_w x_n) (phi s_next))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
          (dot N (fun j : nat => w_R j - w j) (phi s)
             + gamma * dot N w (phi s_next)))
    /\
    (sumN 4
       (fun k : nat =>
          match k with
          | 0%nat =>
              c_w * kc * rho * Delta
                * dot N (phi s) (p4_w x_n)
          | 1%nat =>
              c_pi * ka * force_pi sig_pi rho Delta R_act
                * dot M (psi s) (p4_pi x_n)
          | 2%nat =>
              0 * dot M (psi s) (p4_mu x_n)
          | _ =>
              c_eta * (i_n + gamma * rho * kc - f_next)
                * dot M (psi s_next) (p4_aux x_n)
          end)
       = c_w * kc * rho * Delta
           * dot N (phi s) (p4_w x_n)
         + c_pi * ka * force_pi sig_pi rho Delta R_act
             * dot M (psi s) (p4_pi x_n)
         + 0 * dot M (psi s) (p4_mu x_n)
         + c_eta * (i_n + gamma * rho * kc - f_next)
             * dot M (psi s_next) (p4_aux x_n)).
Proof.
  intros N M gamma phi psi w w_R s s_next x_n
         c_w c_pi c_eta kc ka rho Delta R_act sig_pi i_n f_next HN HM.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Vec nat
             (p4_w x_n) (fun _ : Vec => s_next)
             (fun (y1 : Vec) (y2 : nat) => dot N y1 (phi y2))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (F_pi := force_pi sig_pi rho Delta R_act).
    cbn [sumN].
    ring.
Qed.
