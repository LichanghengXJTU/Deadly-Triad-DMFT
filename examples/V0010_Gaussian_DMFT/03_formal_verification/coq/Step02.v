From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0010_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (p : Param3)
         (sig_pi rho Delta R_act : R)
         (k_a f_star : R)
         (eta_w eta_pi B_r Ndim Mdim : R)
         (HN : 0 < INR N)
         (HB : 0 < B_r) (HNb : 0 < Ndim) (HMb : 0 < Mdim),
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
           (dot N (fun j => w_R j - w j) (phi s)
            + gamma * dot N w (phi s_next)))
    /\
    (B_r *
        ((eta_w / (B_r * sqrt Ndim)) *
           (f_star * rho * Delta * dot N (p_w p) (phi s))
         + (eta_pi / (B_r * sqrt Mdim)) *
           (k_a * force_pi sig_pi rho Delta R_act *
              dot N (p_pi p) (phi s_next)))
       = sqrt B_r *
          ((eta_w / (sqrt B_r * sqrt Ndim)) *
             (f_star * rho * Delta * dot N (p_w p) (phi s))
           + (eta_pi / (sqrt B_r * sqrt Mdim)) *
             (k_a * force_pi sig_pi rho Delta R_act *
                dot N (p_pi p) (phi s_next))))
    /\
    (dot N (fun j => p_w p j + gamma * p_pi p j + p_mu p j) (phi s)
       = dot N (p_w p) (phi s)
         + gamma * dot N (p_pi p) (phi s)
         + dot N (p_mu p) (phi s)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - remember (f_star * rho * Delta * dot N (p_w p) (phi s)) as Fw eqn:HFw.
    remember (k_a * force_pi sig_pi rho Delta R_act *
              dot N (p_pi p) (phi s_next)) as Fpi eqn:HFpi.
    set (sb := sqrt B_r).
    set (sn := sqrt Ndim).
    set (sm := sqrt Mdim).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsn_pos : 0 < sn) by (unfold sn; apply sqrt_lt_R0; lra).
    assert (Hsm_pos : 0 < sm) by (unfold sm; apply sqrt_lt_R0; lra).
    assert (Hsb_sq : sb * sb = B_r) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsb_sq.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq; nra).
  - unfold dot.
    assert (Hstep1 :
      sumN N (fun j => (p_w p j + gamma * p_pi p j + p_mu p j) * phi s j)
      = sumN N (fun j =>
          p_w p j * phi s j
          + (gamma * (p_pi p j * phi s j) + p_mu p j * phi s j))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hstep1.
    rewrite sumN_plus.
    assert (Hstep2 :
      sumN N (fun j => gamma * (p_pi p j * phi s j) + p_mu p j * phi s j)
      = sumN N (fun j => gamma * (p_pi p j * phi s j))
        + sumN N (fun j => p_mu p j * phi s j)).
    { apply sumN_plus. }
    rewrite Hstep2.
    rewrite sumN_scale_l.
    ring.
Qed.
