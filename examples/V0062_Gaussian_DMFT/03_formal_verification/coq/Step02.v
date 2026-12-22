From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0062_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (gamma : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Pet : Param4)
         (eta_w eta_pi eta_f sig_pi rho Delta R_act i_src b_mu : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    sig_pi <> 0 ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s)
           + gamma * dot N w (phi s_next)) )
    /\
    ( b_mu + proj_V M psi (p4_mu Pet) s - proj_V M psi (p4_pi Pet) s
      = b_mu + (proj_V M psi (p4_mu Pet) s - proj_V M psi (p4_pi Pet) s) )
    /\
    ( ( (eta_w / (INR Bbatch * sqrt (INR N)))
          * (rho * Delta * proj_V N phi (p4_w Pet) s)
        + (eta_pi / (INR Bbatch * sqrt (INR M)))
          * (force_pi sig_pi rho Delta R_act * proj_V M psi (p4_pi Pet) s)
        + (eta_f / (INR Bbatch * sqrt (INR M)))
          * (i_src + gamma * rho * (1 + proj_V M psi (p4_aux Pet) s)
                   - (1 + proj_V M psi (p4_aux Pet) s_next)) )
      =
      ( (eta_w / INR Bbatch)
          * (rho * Delta * (proj_V N phi (p4_w Pet) s / sqrt (INR N)))
        + (eta_pi / INR Bbatch)
          * (force_pi sig_pi rho Delta R_act
             * (proj_V M psi (p4_pi Pet) s / sqrt (INR M)))
        + (eta_f / INR Bbatch)
          * ((i_src + gamma * rho * (1 + proj_V M psi (p4_aux Pet) s)
                    - (1 + proj_V M psi (p4_aux Pet) s_next))
             / sqrt (INR M)) ) ).
Proof.
  intros Y1 Y2 t1 t2 G N M Bbatch gamma phi psi w w_R s s_next Pet
         eta_w eta_pi eta_f sig_pi rho Delta R_act i_src b_mu
         HposN HposM HposB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HposN.
  - ring.
  - assert (HBnz : INR Bbatch <> 0) by lra.
    assert (HNnz : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; exact HposN).
    assert (HMnz : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; exact HposM).
    assert (HBNnz : INR Bbatch * sqrt (INR N) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [ exact HposB | apply sqrt_lt_R0; exact HposN ]).
    assert (HBMnz : INR Bbatch * sqrt (INR M) <> 0)
      by (apply Rgt_not_eq; apply Rmult_lt_0_compat;
          [ exact HposB | apply sqrt_lt_R0; exact HposM ]).
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
