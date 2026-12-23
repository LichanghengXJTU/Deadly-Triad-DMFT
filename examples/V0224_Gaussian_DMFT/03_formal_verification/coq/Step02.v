From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0224_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma etaw etapi etaf sig_pi kc rho Delta ip R_act : R)
         (phi psi : nat -> Vec) (s s_next : nat) (p : Param4) (w_R : Vec),
    (0 < INR N) ->
    (0 < INR M) ->
    (0 < INR B) ->
    (sig_pi <> 0) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next -
       proj_V N phi (p4_w p) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w p j) (phi s) +
        gamma * dot N (p4_w p) (phi s_next)))
    /\
    (((etaw / (INR B * sqrt (INR N))) *
        (kc * rho * Delta * proj_V N phi (p4_w p) s) +
      (etapi / (INR B * sqrt (INR M))) *
        ((1 + proj_V M psi (p4_aux p) s) *
           force_pi sig_pi rho Delta R_act) +
      (etaf / (INR B * sqrt (INR M))) *
        ((ip + gamma * rho * (1 + proj_V M psi (p4_aux p) s) -
           (1 + proj_V M psi (p4_aux p) s_next)) *
          proj_V M psi (p4_aux p) s_next))
     =
     ((sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) *
        kc * rho * Delta * proj_V N phi (p4_w p) s / sqrt (INR B) +
      etapi * (1 + proj_V M psi (p4_aux p) s) * rho * Delta * R_act /
        (INR B * sqrt (INR M) * sig_pi ^ 2) +
      etaf * (ip + gamma * rho * (1 + proj_V M psi (p4_aux p) s) -
        (1 + proj_V M psi (p4_aux p) s_next)) *
        proj_V M psi (p4_aux p) s_next /
        (INR B * sqrt (INR M)))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma etaw etapi etaf sig_pi kc rho Delta ip R_act phi psi s s_next p w_R HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_R s s_next HN).
  - unfold force_pi.
    assert (HsqrtNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HsqrtMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HsqrtBpos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
    assert (Hsig2pos : 0 < sig_pi ^ 2).
    { destruct (Rlt_le_dec sig_pi 0) as [Hneg | Hge].
      - nra.
      - assert (Hpos : 0 < sig_pi) by lra. nra. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; nra).
Qed.
