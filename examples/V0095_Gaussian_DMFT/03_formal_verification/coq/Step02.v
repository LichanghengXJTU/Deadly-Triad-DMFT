From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0095_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma eta_w eta_pi sig_pi Bbatch f_star rho Delta R_act : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    Bbatch <> 0 ->
    sig_pi <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    ((eta_w / (Bbatch * sqrt (INR N))) * (f_star * rho * Delta) =
       (eta_w / Bbatch) * f_star * rho * Delta / sqrt (INR N)) /\
    ((eta_pi / (Bbatch * sqrt (INR M))) *
       (f_star * force_pi sig_pi rho Delta R_act) =
       (eta_pi / Bbatch) * f_star * rho * Delta * R_act /
         (sig_pi ^ 2 * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi sig_pi Bbatch f_star
         rho Delta R_act phi w w_R s s_next HN HM HB Hs.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; exact HN. }
    assert (HBsN : Bbatch * sqrt (INR N) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [H1 | H2].
      - exact (HB H1).
      - exact (HsN H2). }
    field; repeat split; try assumption; try lra; try nra.
  - assert (HsM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq; apply sqrt_lt_R0; exact HM. }
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro H0; apply Hs; nra. }
    assert (HBsM : Bbatch * sqrt (INR M) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [H1 | H2].
      - exact (HB H1).
      - exact (HsM H2). }
    assert (Hsig2sM : sig_pi ^ 2 * sqrt (INR M) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [H1 | H2].
      - exact (Hsig2 H1).
      - exact (HsM H2). }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra.
Qed.
