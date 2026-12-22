From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0074_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma sig_pi rho Delta R_act ka_w ka_pi ka_mu ka_eta : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (p : Param4),
    0 < INR N ->
    (dirac_eval s (fun s0 : nat =>
        dirac_eval p (fun q : Param4 =>
          proj_V N phi (p4_w q) s0)) =
     proj_V N phi (p4_w p) s)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    (sumN M (fun j : nat =>
        p4_w p j * ka_w
        + p4_pi p j * (ka_pi * force_pi sig_pi rho Delta R_act)
        + p4_mu p j * ka_mu
        + p4_aux p j * ka_eta)
     =
     ka_w * sumN M (p4_w p)
     + ka_pi * force_pi sig_pi rho Delta R_act * sumN M (p4_pi p)
     + ka_mu * sumN M (p4_mu p)
     + ka_eta * sumN M (p4_aux p)).
Proof.
  intros N M gamma sig_pi rho Delta R_act ka_w ka_pi ka_mu ka_eta phi w w_R s s_next p HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat Param4 s (fun _ : nat => p)
             (fun (s0 : nat) (q : Param4) => proj_V N phi (p4_w q) s0)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_r.
    ring.
Qed.
