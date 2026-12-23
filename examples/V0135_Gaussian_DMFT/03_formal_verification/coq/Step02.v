From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0135_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma eta_w eta_pi kc ka rho Delta_act R_act sig_pi phiw psipi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next s0 : nat)
         (next_s : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    and (dirac_eval s0 (fun y1 => dirac_eval (next_s y1) (fun y2 => G y1 y2)) =
           G s0 (next_s s0))
        (and (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
                (dot N (fun j => w_R j - w j) (phi s) +
                 gamma * dot N w (phi s_next)) / sqrt (INR N))
             (sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) *
                (kc * rho * Delta_act * phiw)
                + (eta_pi / (INR B * sqrt (INR M))) *
                    (ka * force_pi sig_pi rho Delta_act R_act * psipi)
              =
              (eta_w / (sqrt (INR B) * sqrt (INR N))) *
                (kc * rho * Delta_act * phiw)
                + (eta_pi / (INR B * sqrt (INR M))) *
                    (ka * (rho * Delta_act * R_act / (sig_pi ^ 2)) * psipi))).
Proof.
  intros N M B gamma eta_w eta_pi kc ka rho Delta_act R_act sig_pi phiw psipi
         phi w w_R s s_next s0 next_s G HN HM HB Hsig.
  repeat match goal with
         | |- and _ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination nat nat s0 next_s G).
  - assert (HN_nz : INR N <> 0) by lra.
    assert (HsqrtN_nz : sqrt (INR N) <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    rewrite (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    field; assumption.
  - assert (Hscale :
      sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) *
        (kc * rho * Delta_act * phiw) =
      (eta_w / (sqrt (INR B) * sqrt (INR N))) *
        (kc * rho * Delta_act * phiw)).
    {
      set (sB := sqrt (INR B)).
      set (sN := sqrt (INR N)).
      assert (HsB_sq : sB * sB = INR B)
        by (unfold sB; apply sqrt_sqrt; lra).
      assert (HsB_nz : sB <> 0)
        by (unfold sB; apply Rgt_not_eq, sqrt_lt_R0; lra).
      assert (HsN_nz : sN <> 0)
        by (unfold sN; apply Rgt_not_eq, sqrt_lt_R0; lra).
      assert (HsB_sN_nz : sB * sN <> 0)
        by (intro H0; apply Rmult_integral in H0; destruct H0 as [H0|H0];
            [exact (HsB_nz H0)|exact (HsN_nz H0)]).
      assert (HsB_sq_sN_nz : sB * sB * sN <> 0)
        by (intro H0; apply Rmult_integral in H0; destruct H0 as [H12|H3];
            [apply Rmult_integral in H12; destruct H12 as [H|H];
             [exact (HsB_nz H)|exact (HsB_nz H)] |
             exact (HsN_nz H3)]).
      rewrite <- HsB_sq.
      field; repeat split; assumption.
    }
    unfold force_pi.
    rewrite Hscale.
    reflexivity.
Qed.
