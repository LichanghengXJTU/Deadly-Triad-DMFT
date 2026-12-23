From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0154_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N B : nat) (HN : 0 < INR N)
         (gamma : R)
         (phi : nat -> Vec)
         (w_R : Vec)
         (s s_next : nat)
         (P : Param3)
         (sig_pi c_pi : R)
         (rho Delta R_act : nat -> R),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next - proj_V N phi (p_w P) s =
      / sqrt (INR N) *
      (dot N (fun j => w_R j - p_w P j) (phi s) +
       gamma * dot N (p_w P) (phi s_next)))
  /\ (c_pi * sumN B (fun b => force_pi sig_pi (rho b) (Delta b) (R_act b)) =
      (c_pi / sig_pi ^ 2) * sumN B (fun b => rho b * Delta b * R_act b))
  /\ (sumN B (fun b => dot N (p_pi P) (phi b)) =
      dot N (p_pi P) (fun j => sumN B (fun b => phi b j)))
  /\ (sumN B (fun b => dot N (p_mu P) (phi b)) =
      dot N (p_mu P) (fun j => sumN B (fun b => phi b j))).
Proof.
  intros.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).
  - unfold force_pi, Rdiv.
    rewrite sumN_scale_r.
    ring.
  - unfold dot.
    rewrite sumN_comm.
    apply sumN_ext.
    intros j Hj.
    rewrite sumN_scale_l.
    reflexivity.
  - unfold dot.
    rewrite sumN_comm.
    apply sumN_ext.
    intros j Hj.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
