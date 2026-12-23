From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0173_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi psi : nat -> Vec)
         (w w_R : Vec) (P : Param4) (s s_next : nat)
         (f_eta rho Delta R_act i_next f_eta_next sig_pi : R),
    0 < INR N ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (dot N (p4_w P) (fun j => f_eta * rho * Delta * phi s j) =
     (f_eta * rho * Delta) * dot N (p4_w P) (phi s)) /\
    (dot M (p4_pi P)
       (fun j => f_eta * force_pi sig_pi rho Delta R_act * psi s j) =
     f_eta * force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s)) /\
    (dot M (p4_aux P)
       (fun j => (i_next + gamma * rho * f_eta - f_eta_next) * psi s_next j) =
     i_next * dot M (p4_aux P) (psi s_next) +
     gamma * rho * f_eta * dot M (p4_aux P) (psi s_next) -
     f_eta_next * dot M (p4_aux P) (psi s_next)) /\
    (dot M (p4_mu P) (fun j => p4_pi P j - p4_mu P j) =
     dot M (p4_mu P) (p4_pi P) - dot M (p4_mu P) (p4_mu P)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi psi w w_R P s s_next
         f_eta rho Delta R_act i_next f_eta_next sig_pi HN.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros j Hj.
    ring.
  - unfold dot.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros j Hj.
    ring.
  - unfold dot.
    assert (Heta :
      sumN M
        (fun j : nat =>
           p4_aux P j * ((i_next + gamma * rho * f_eta - f_eta_next) * psi s_next j)) =
      (i_next + gamma * rho * f_eta - f_eta_next) *
      sumN M (fun j : nat => p4_aux P j * psi s_next j)).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite Heta.
    ring.
  - unfold dot.
    rewrite <- sumN_minus.
    apply sumN_ext.
    intros j Hj.
    ring.
Qed.
