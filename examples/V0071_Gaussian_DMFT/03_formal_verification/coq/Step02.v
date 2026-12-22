From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0071_step02_dirac_embedding_and_td_decomp :
  forall (P : Param3) (N M Bbatch : nat)
         (gamma eta_w eta_pi k0 rho Delta R_act sig_pi : R)
         (w_R : Vec) (phi psi : nat -> Vec) (s s_next : nat)
         (G : Vec -> Vec -> Vec -> R)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR Bbatch)
         (Hsig : 0 < sig_pi),
  (dirac_eval (p_w P)
      (fun w => dirac_eval (p_pi P)
        (fun thpi => dirac_eval (p_mu P) (fun thmu => G w thpi thmu)))
   = G (p_w P) (p_pi P) (p_mu P))
  /\
  (proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next - proj_V N phi (p_w P) s
   = / sqrt (INR N) *
       (dot N (fun j => w_R j - p_w P j) (phi s)
        + gamma * dot N (p_w P) (phi s_next)))
  /\
  ((sqrt (INR Bbatch) * (eta_w / (INR Bbatch * sqrt (INR N)))) *
      (k0 * rho * Delta * proj_V N phi (p_w P) s)
    + (sqrt (INR Bbatch) * (eta_pi / (INR Bbatch * sqrt (INR M)))) *
      (force_pi sig_pi rho Delta R_act * proj_V M psi (p_pi P) s)
   = (eta_w / (sqrt (INR Bbatch) * sqrt (INR N))) *
      (k0 * rho * Delta * proj_V N phi (p_w P) s)
    + (eta_pi / (sqrt (INR Bbatch) * sqrt (INR M))) *
      ((rho * Delta * R_act / (sig_pi ^ 2)) * proj_V M psi (p_pi P) s)).
Proof.
  intros P N M Bbatch gamma eta_w eta_pi k0 rho Delta R_act sig_pi
         w_R phi psi s s_next G HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - unfold dirac_eval; reflexivity.
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - set (sB := sqrt (INR Bbatch)).
    set (sN := sqrt (INR N)).
    set (sM := sqrt (INR M)).
    assert (HsB_gt : 0 < sB) by (unfold sB; apply sqrt_lt_R0; exact HB).
    assert (HsN_gt : 0 < sN) by (unfold sN; apply sqrt_lt_R0; exact HN).
    assert (HsM_gt : 0 < sM) by (unfold sM; apply sqrt_lt_R0; exact HM).
    assert (HBprod : sB * sB = INR Bbatch).
    { unfold sB.
      change (sqrt (INR Bbatch) * sqrt (INR Bbatch)) with (Rsqr (sqrt (INR Bbatch))).
      apply Rsqr_sqrt. lra. }
    unfold force_pi.
    set (C := k0 * rho * Delta * proj_V N phi (p_w P) s).
    set (D := (rho * Delta * R_act / (sig_pi ^ 2)) * proj_V M psi (p_pi P) s).
    rewrite <- HBprod.
    assert (Hcoefw : sB * (eta_w / (sB * sB * sN)) * C = (eta_w / (sB * sN)) * C).
    { field; repeat split; try nra; try lra; try (apply Rgt_not_eq; lra). }
    assert (Hcoefpi : sB * (eta_pi / (sB * sB * sM)) * D = (eta_pi / (sB * sM)) * D).
    { field; repeat split; try nra; try lra; try (apply Rgt_not_eq; lra). }
    rewrite Hcoefw, Hcoefpi.
    reflexivity.
Qed.
