From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0004_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (B_batch eta_w eta_pi eta_eta rho Delta R_act sig_pi
          f_eta f_eta_next ind kw kpi keta : R),
    0 < INR N ->
    0 < INR M ->
    0 < B_batch ->
    kw = sqrt B_batch * (eta_w / (B_batch * sqrt (INR N))) ->
    kpi = sqrt B_batch * (eta_pi / (B_batch * sqrt (INR M))) ->
    keta = sqrt B_batch * (eta_eta / (B_batch * sqrt (INR M))) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
    ((eta_w / (B_batch * sqrt (INR N))) * (rho * Delta * proj_V N phi w s) +
     (eta_pi / (B_batch * sqrt (INR M))) *
       (f_eta * force_pi sig_pi rho Delta R_act) +
     (eta_eta / (B_batch * sqrt (INR M))) *
       (ind + gamma * rho * f_eta - f_eta_next) =
     (kw * (rho * Delta * proj_V N phi w s) +
      kpi * (f_eta * force_pi sig_pi rho Delta R_act) +
      keta * (ind + gamma * rho * f_eta - f_eta_next)) / sqrt B_batch).
Proof.
  intros N M gamma phi w w_R s s_next t1 t2 G
         B_batch eta_w eta_pi eta_eta rho Delta R_act sig_pi
         f_eta f_eta_next ind kw kpi keta HN HM HB Hkw Hkpi Hketa.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp.
    exact HN.
  - set (Fw := rho * Delta * proj_V N phi w s).
    set (Fpi := f_eta * force_pi sig_pi rho Delta R_act).
    set (Feta := ind + gamma * rho * f_eta - f_eta_next).
    set (cw := eta_w / (B_batch * sqrt (INR N))) in *.
    set (cpi := eta_pi / (B_batch * sqrt (INR M))) in *.
    set (ceta := eta_eta / (B_batch * sqrt (INR M))) in *.
    set (sB := sqrt B_batch) in *.
    assert (HsB : sB <> 0).
    { unfold sB. apply Rgt_not_eq, sqrt_lt_R0. lra. }
    rewrite Hkw, Hkpi, Hketa.
    field; repeat split; try exact HsB; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
