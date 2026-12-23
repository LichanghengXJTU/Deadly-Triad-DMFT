From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0237_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M B : nat) (P : Param4)
         (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (psi : nat -> Vec)
         (etaw etapi etaf sig_pi rho Delta R_act fetaS fetaSp inSp fstar : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval t1
       (fun y1 : Y1 =>
          dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2))
       = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s
        = / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next)))
    /\ (
         (etaw / (INR B * sqrt (INR N))) *
           (rho * fetaS * Delta * dot N (p4_w P) (phi s))
       + (etapi / (INR B * sqrt (INR M))) *
           (fstar * force_pi sig_pi rho Delta R_act *
              dot M (p4_pi P) (psi s))
       + (etaf / (INR B * sqrt (INR M))) *
           ((inSp + gamma * rho * fetaS - fetaSp) *
              dot M (p4_aux P) (psi s_next))
       + 0 * dot M (p4_mu P) (psi s)
       =
         ((sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) /
            sqrt (INR B)) *
           (rho * fetaS * Delta * dot N (p4_w P) (phi s))
       + ((sqrt (INR B) * (etapi / (INR B * sqrt (INR M)))) /
            sqrt (INR B)) *
           (fstar * force_pi sig_pi rho Delta R_act *
              dot M (p4_pi P) (psi s))
       + ((sqrt (INR B) * (etaf / (INR B * sqrt (INR M)))) /
            sqrt (INR B)) *
           ((inSp + gamma * rho * fetaS - fetaSp) *
              dot M (p4_aux P) (psi s_next))
       + 0 * dot M (p4_mu P) (psi s)
       ).
Proof.
  intros Y1 Y2 t1 t2 G N M B P gamma phi w w_R s s_next psi
         etaw etapi etaf sig_pi rho Delta R_act fetaS fetaSp inSp fstar
         HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp. exact HN.
  - field;
      repeat split;
      try assumption;
      try lra;
      try nra;
      try (apply Rgt_not_eq; lra);
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq;
           repeat apply Rmult_lt_0_compat;
           try lra;
           try (apply sqrt_lt_R0; lra));
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
