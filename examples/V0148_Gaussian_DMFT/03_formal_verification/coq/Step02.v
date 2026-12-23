From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step02_dot_add_scale :
  forall (N : nat) (u v f : Vec) (c : R),
    dot N u (fun j => v j + c * f j) =
    dot N u v + c * dot N u f.
Proof.
  intros N u v f c.
  unfold dot.
  assert (H : sumN N (fun j => u j * (v j + c * f j)) =
              sumN N (fun j => u j * v j + c * (u j * f j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite H.
  rewrite sumN_plus.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Theorem v0148_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (X J : Param4)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (gamma : R)
         (c_w c_pi c_mu c_eta : R)
         (Fw Fpi Fmu Feta : Vec)
         (B_r eta_pi sig_pi rho Delta R_act : R)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    0 < sig_pi ->
    ( dirac_eval t1
        (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next
        - proj_V N phi w s
      = / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s)
         + gamma * dot N w (phi s_next)) )
    /\
    ( dot N (p4_w J) (fun j => p4_w X j + c_w * Fw j)
      + dot N (p4_pi J) (fun j => p4_pi X j + c_pi * Fpi j)
      + dot N (p4_mu J) (fun j => p4_mu X j + c_mu * Fmu j)
      + dot M (p4_aux J) (fun j => p4_aux X j + c_eta * Feta j)
      =
      ( dot N (p4_w J) (p4_w X)
        + dot N (p4_pi J) (p4_pi X)
        + dot N (p4_mu J) (p4_mu X)
        + dot M (p4_aux J) (p4_aux X) )
      + ( c_w * dot N (p4_w J) Fw
          + c_pi * dot N (p4_pi J) Fpi
          + c_mu * dot N (p4_mu J) Fmu
          + c_eta * dot M (p4_aux J) Feta ) )
    /\
    ( B_r * (eta_pi / (B_r * sqrt (INR M))) *
        force_pi sig_pi rho Delta R_act
      = eta_pi / sqrt (INR M) * force_pi sig_pi rho Delta R_act ).
Proof.
  intros N M X J phi w w_R s s_next gamma c_w c_pi c_mu c_eta
         Fw Fpi Fmu Feta B_r eta_pi sig_pi rho Delta R_act
         t1 t2 G HN HM HB HS.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - rewrite (Step02_dot_add_scale N (p4_w J) (p4_w X) Fw c_w).
    rewrite (Step02_dot_add_scale N (p4_pi J) (p4_pi X) Fpi c_pi).
    rewrite (Step02_dot_add_scale N (p4_mu J) (p4_mu X) Fmu c_mu).
    rewrite (Step02_dot_add_scale M (p4_aux J) (p4_aux X) Feta c_eta).
    ring.
  - assert (HBnz : B_r <> 0) by lra.
    assert (Hspos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    field; repeat split; try lra; try nra; try exact HBnz;
      try (apply Rgt_not_eq; nra).
Qed.
