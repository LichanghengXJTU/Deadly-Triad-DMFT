From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0216_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma eta_w eta_pi sig_pi Bbatch rho Delta R_act : R)
         (phi psi : nat -> Vec)
         (w w_R theta_pi theta_mu : Vec)
         (s s_next : nat)
         (F_w F_pi : nat -> R)
         (c_w c_pi : R)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
    0 < INR N ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next)))
    /\ (force_pi sig_pi rho Delta R_act = rho * (Delta * R_act / sig_pi ^ 2))
    /\ (sumN M (fun b => c_w * F_w b + c_pi * F_pi b) =
        c_w * sumN M F_w + c_pi * sumN M F_pi)
    /\ (dot M (fun j => theta_pi j - theta_mu j) (psi s) =
        dot M theta_pi (psi s) - dot M theta_mu (psi s)).
Proof.
  intros N M gamma eta_w eta_pi sig_pi Bbatch rho Delta R_act phi psi w w_R theta_pi theta_mu s s_next F_w F_pi c_w c_pi Y1 Y2 t1 t2 G HN Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hsig2 : sig_pi ^ 2 <> 0).
    { intro H0.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in H0 by ring.
      destruct (Rmult_integral sig_pi sig_pi H0) as [Heq | Heq].
      - apply Hsig. exact Heq.
      - apply Hsig. exact Heq. }
    unfold force_pi.
    field.
    repeat split; try lra; try nra; try assumption.
  - rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity.
  - unfold dot.
    rewrite <- sumN_minus.
    apply sumN_ext.
    intros j Hj.
    ring.
Qed.
