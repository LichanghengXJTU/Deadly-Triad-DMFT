From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0028_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (gamma sig_pi rho Delta b_mu : R)
         (Hsp2 : sig_pi ^ 2 <> 0)
         (phi : nat -> Vec) (w_R : Vec) (s s_next : nat)
         (p : Param3) (psi : Vec),
    dirac_eval t1
      (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)
    /\
    (proj_V N phi w_R s
       + gamma * proj_V N phi (p_w p) s_next
       - proj_V N phi (p_w p) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - (p_w p) j) (phi s)
        + gamma * dot N (p_w p) (phi s_next)))
    /\
    ((b_mu + dot M (p_mu p) psi / sqrt (INR M))
       - dot M (p_pi p) psi / sqrt (INR M) =
     b_mu + dot M (fun j => p_mu p j - p_pi p j) psi
       / sqrt (INR M))
    /\
    (force_pi sig_pi rho Delta (dot M (p_pi p) psi / sqrt (INR M)) =
     sumN M
       (fun j =>
          (rho * Delta / sig_pi ^ 2) *
          (((p_pi p) j * psi j) / sqrt (INR M)))).
Proof.
  intros Y1 Y2 t1 t2 G N M HN HM gamma sig_pi rho Delta b_mu
         Hsp2 phi w_R s s_next p psi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi (p_w p) w_R s s_next HN).
  - unfold dot.
    replace (sumN M (fun j : nat => (p_mu p j - p_pi p j) * psi j))
      with (sumN M (fun j : nat => p_mu p j * psi j - p_pi p j * psi j))
      by (apply sumN_ext; intros j Hj; ring).
    rewrite sumN_minus.
    field; repeat split; try assumption; try lra; try nra;
      try (apply not_eq_sym; apply Rlt_not_eq; apply sqrt_lt_R0; lra).
  - unfold force_pi, dot.
    assert (Hscale : sumN M (fun j : nat => ((p_pi p) j * psi j) / sqrt (INR M)) =
                     (sumN M (fun j : nat => (p_pi p) j * psi j)) / sqrt (INR M)).
    { unfold Rdiv.
      rewrite (sumN_scale_r M (/ sqrt (INR M)) (fun j : nat => (p_pi p) j * psi j)).
      reflexivity. }
    rewrite (sumN_scale_l M (rho * Delta / sig_pi ^ 2)
               (fun j : nat => ((p_pi p) j * psi j) / sqrt (INR M))).
    rewrite Hscale.
    field; repeat split; try assumption; try lra; try nra;
      try (apply not_eq_sym; apply Rlt_not_eq; apply sqrt_lt_R0; lra).
Qed.
