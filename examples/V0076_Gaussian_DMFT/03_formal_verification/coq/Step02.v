From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0076_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (sig_pi rho Delta R_act eta_w eta_pi Bbatch k_c k_a theta_pi_dot_psi : R)
         (Mdim : nat),
    (0 < INR N) ->
    (0 < INR Mdim) ->
    sig_pi <> 0 ->
    Bbatch <> 0 ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) )
    /\ ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
         = / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s)
                             + gamma * dot N w (phi s_next)) )
    /\ ( (eta_w / (Bbatch * sqrt (INR N)))
           * (k_c * rho * Delta * proj_V N phi w s)
         = eta_w * k_c * rho * Delta * proj_V N phi w s
           / (Bbatch * sqrt (INR N)) )
    /\ ( k_a * (theta_pi_dot_psi / sqrt (INR Mdim))
           * force_pi sig_pi rho Delta R_act
         = k_a * theta_pi_dot_psi * rho * Delta * R_act
           / (sqrt (INR Mdim) * sig_pi ^ 2) )
    /\ ( (eta_pi / (Bbatch * sqrt (INR Mdim)))
           * (k_a * (theta_pi_dot_psi / sqrt (INR Mdim))
              * force_pi sig_pi rho Delta R_act)
         = eta_pi * k_a * theta_pi_dot_psi * rho * Delta * R_act
           / (Bbatch * sqrt (INR Mdim) * sqrt (INR Mdim) * sig_pi ^ 2) ).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         sig_pi rho Delta R_act eta_w eta_pi Bbatch k_c k_a theta_pi_dot_psi Mdim
         HN HM Hsig HB.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HBN : Bbatch * sqrt (INR N) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [HB0 | Hs0].
      - exact (HB HB0).
      - exact ((Rgt_not_eq _ _ (sqrt_lt_R0 _ HN)) Hs0). }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HMpos : 0 < sqrt (INR Mdim)) by (apply sqrt_lt_R0; exact HM).
    assert (HMsqrt_nz : sqrt (INR Mdim) <> 0) by (apply Rgt_not_eq; exact HMpos).
    assert (Hsqnz : sig_pi ^ 2 <> 0).
    { intro H0. apply Hsig.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in H0 by ring.
      apply Rmult_integral in H0. destruct H0; assumption. }
    assert (HMSP : sqrt (INR Mdim) * sig_pi ^ 2 <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [Hs0 | Hp0].
      - exact (HMsqrt_nz Hs0).
      - exact (Hsqnz Hp0). }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - assert (HMpos : 0 < sqrt (INR Mdim)) by (apply sqrt_lt_R0; exact HM).
    assert (HMsqrt_nz : sqrt (INR Mdim) <> 0) by (apply Rgt_not_eq; exact HMpos).
    assert (Hsqnz : sig_pi ^ 2 <> 0).
    { intro H0. apply Hsig.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in H0 by ring.
      apply Rmult_integral in H0. destruct H0; assumption. }
    assert (HBsqrtM : Bbatch * sqrt (INR Mdim) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [HB0 | Hs0].
      - exact (HB HB0).
      - exact (HMsqrt_nz Hs0). }
    assert (HBsqrtM2 : Bbatch * sqrt (INR Mdim) * sqrt (INR Mdim) <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [HBsqrtM0 | Hs0].
      - exact (HBsqrtM HBsqrtM0).
      - exact (HMsqrt_nz Hs0). }
    assert (HMSP : sqrt (INR Mdim) * sig_pi ^ 2 <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [Hs0 | Hp0].
      - exact (HMsqrt_nz Hs0).
      - exact (Hsqnz Hp0). }
    assert (Hden5 : Bbatch * sqrt (INR Mdim) * sqrt (INR Mdim) * sig_pi ^ 2 <> 0).
    { intro H0. apply Rmult_integral in H0. destruct H0 as [Hleft | Hsq0].
      - apply Rmult_integral in Hleft. destruct Hleft as [HBsqrtM0 | Hs0].
        + exact (HBsqrtM HBsqrtM0).
        + exact (HMsqrt_nz Hs0).
      - exact (Hsqnz Hsq0). }
    unfold force_pi.
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
