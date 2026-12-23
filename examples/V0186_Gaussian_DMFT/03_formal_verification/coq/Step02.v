From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0186_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) =
     G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j : nat => w_R j - w j) (phi s) +
                       gamma * dot N w (phi s_next)))
  /\
  (forall (N : nat) (P : Param3) (kc ka sig_pi rho Delta R_act : R),
     dot N (p_w P)
       (fun j : nat =>
          kc * force_pi sig_pi rho Delta R_act * (p_pi P) j +
          ka * (p_mu P) j) =
     kc * force_pi sig_pi rho Delta R_act * dot N (p_w P) (p_pi P) +
     ka * dot N (p_w P) (p_mu P)).
Proof.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - intros Y1 Y2 t1 t2 G.
    exact (eq06_dirac_embedding_elimination t1 t2 G).
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros N P kc ka sig_pi rho Delta R_act.
    set (F := force_pi sig_pi rho Delta R_act).
    unfold dot.
    assert (Hsplit :
      sumN N (fun j : nat =>
                p_w P j * (kc * F * (p_pi P) j + ka * (p_mu P) j))
      = sumN N (fun j : nat =>
                p_w P j * (kc * F * (p_pi P) j) +
                p_w P j * (ka * (p_mu P) j))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hsplit, sumN_plus.
    assert (H1 :
      sumN N (fun j : nat => p_w P j * (kc * F * (p_pi P) j))
      = (kc * F) * sumN N (fun j : nat => p_w P j * (p_pi P) j)).
    { rewrite <- (sumN_scale_l N (kc * F)
                    (fun j : nat => p_w P j * (p_pi P) j)).
      apply sumN_ext. intros j Hj. ring. }
    assert (H2 :
      sumN N (fun j : nat => p_w P j * (ka * (p_mu P) j))
      = ka * sumN N (fun j : nat => p_w P j * (p_mu P) j)).
    { rewrite <- (sumN_scale_l N ka
                    (fun j : nat => p_w P j * (p_mu P) j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite H1, H2.
    reflexivity.
Qed.
