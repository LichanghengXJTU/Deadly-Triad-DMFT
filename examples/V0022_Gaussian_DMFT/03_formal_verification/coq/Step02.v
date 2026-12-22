From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0022_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (B_r eta_w eta_pi sig_pi gamma kc rho Delta R_act : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    sig_pi <> 0 ->
    (dirac_eval s
       (fun s1 => dirac_eval s_next
          (fun s2 => dot N (phi s1) (phi s2)))
       = dot N (phi s) (phi s_next))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
           (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (B_r * sqrt (INR N))) *
        (kc * rho * Delta * proj_V N phi w s)
       = (sqrt B_r * (eta_w / (B_r * sqrt (INR N)))) *
           ((kc * rho * Delta * proj_V N phi w s) / sqrt B_r))
    /\
    ((eta_pi / (B_r * sqrt (INR M))) *
        force_pi sig_pi rho Delta R_act
       = (sqrt B_r * (eta_pi / (B_r * sqrt (INR M)))) *
           (force_pi sig_pi rho Delta R_act / sqrt B_r)).
Proof.
  intros N M B_r eta_w eta_pi sig_pi gamma kc rho Delta R_act
         phi w w_R s s_next HN HM HB Hsig.
  assert (HBr : B_r <> 0) by lra.
  assert (HsB : sqrt B_r <> 0).
  { apply Rgt_not_eq, sqrt_lt_R0; lra. }
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination s (fun _ : nat => s_next)
              (fun i j : nat => dot N (phi i) (phi j))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBdenN : B_r * sqrt (INR N) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero.
      destruct Hzero as [Hz | Hz].
      - apply HBr; exact Hz.
      - apply HsN; exact Hz. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HsM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBdenM : B_r * sqrt (INR M) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero.
      destruct Hzero as [Hz | Hz].
      - apply HBr; exact Hz.
      - apply HsM; exact Hz. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
