From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0184_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_mu sig_pi rho Delta R_act
          kc ka phi_val B theta_pi theta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    sig_pi <> 0 ->
    (dirac_eval t1
       (fun y1 : Y1 =>
          dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (B * sqrt (INR N))) * (kc * rho * Delta * phi_val) +
       (eta_pi / (B * sqrt (INR M))) *
         (ka * force_pi sig_pi rho Delta R_act) +
       eta_mu * (eta_mu * (theta_pi - theta_mu)) =
     (eta_w * kc * rho * Delta * phi_val) / (B * sqrt (INR N)) +
       (eta_pi * ka * rho * Delta * R_act) /
         (B * sqrt (INR M) * sig_pi ^ 2) +
       eta_mu * (eta_mu * (theta_pi - theta_mu))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma eta_w eta_pi eta_mu sig_pi rho Delta R_act
         kc ka phi_val B theta_pi theta_mu phi w w_R s s_next
         HN HM HB Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi.
    assert (HBnz : B <> 0) by lra.
    assert (HSN : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HSM : sqrt (INR M) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0)
      by (intro H0; apply Hsig; nra).
    assert (HBN : B * sqrt (INR N) <> 0).
    { intro H0.
      destruct (Rmult_integral _ _ H0) as [H1 | H2].
      - apply HBnz; exact H1.
      - apply HSN; exact H2. }
    assert (HBM : B * sqrt (INR M) <> 0).
    { intro H0.
      destruct (Rmult_integral _ _ H0) as [H1 | H2].
      - apply HBnz; exact H1.
      - apply HSM; exact H2. }
    assert (HBMS : B * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { intro H0.
      destruct (Rmult_integral _ _ H0) as [H1 | H2].
      - apply HBM; exact H1.
      - apply Hsig2; exact H2. }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
