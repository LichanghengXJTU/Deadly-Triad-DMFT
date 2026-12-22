From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0019_step02_dirac_embedding_and_td_decomp :
  forall (N M Bbatch : nat)
         (gamma eta_w eta_pi sig_pi rho Delta R_act fstar : R)
         (phi psi : nat -> Vec) (w w_R theta_pi : Vec) (s s_next s_pi : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    sig_pi <> 0 ->
    (dirac_eval s (fun y1 : nat =>
        dirac_eval s_next (fun y2 : nat =>
          proj_V N phi w y1 + proj_V N phi w y2)) =
      proj_V N phi w s + proj_V N phi w s_next)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j : nat => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (INR Bbatch * sqrt (INR N))) *
       (INR Bbatch * (rho * Delta * proj_V N phi w s)) =
     eta_w * rho * Delta * proj_V N phi w s / sqrt (INR N))
    /\
    ((eta_pi / (INR Bbatch * sqrt (INR M))) *
       (INR Bbatch * (fstar * force_pi sig_pi rho Delta R_act * proj_V M psi theta_pi s_pi)) =
     eta_pi * fstar * force_pi sig_pi rho Delta R_act * proj_V M psi theta_pi s_pi /
       sqrt (INR M)).
Proof.
  intros N M Bbatch gamma eta_w eta_pi sig_pi rho Delta R_act fstar phi psi w w_R theta_pi s s_next s_pi HN HM HB Hsig.
  assert (HB0 : INR Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
  assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
  assert (HBN : INR Bbatch * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HN]).
  assert (HBM : INR Bbatch * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | apply sqrt_lt_R0; exact HM]).
  assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; nra).
  split; [exact (@eq06_dirac_embedding_elimination nat nat s
           (fun _ : nat => s_next)
           (fun y1 y2 : nat => proj_V N phi w y1 + proj_V N phi w y2)) | split].
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - split.
    + field; repeat split; assumption.
    + unfold force_pi. field; repeat split; assumption.
Qed.
