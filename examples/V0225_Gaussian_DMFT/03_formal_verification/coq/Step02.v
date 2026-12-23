From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0225_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR B)
         (gamma rho Delta R_act sig_pi k_c k_a eta_w eta_pi c_w c_pi k_w : R)
         (phi psi : nat -> Vec)
         (w_R w : Vec) (p : Param3)
         (s s_next s_w s_pi : nat)
         (rho_b Delta_b : nat -> R)
         (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (Hsig : sig_pi <> 0)
         (Hcw : c_w = eta_w / (INR B * sqrt (INR N)))
         (Hcpi : c_pi = eta_pi / (INR B * sqrt (INR M)))
         (Hkw : k_w = sqrt (INR B) * c_w),
  dirac_eval t1
    (fun y1 : nat => dirac_eval (t2 y1) (fun y2 : nat => G y1 y2))
    = G t1 (t2 t1)
  /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
   / sqrt (INR N) *
     (dot N (fun j => w_R j - w j) (phi s) +
      gamma * dot N w (phi s_next)))
  /\
  sumN B
       (fun b =>
          (c_w * k_c) *
            (rho_b b * Delta_b b * dot N (p_w p) (phi s_w)) +
          (c_pi * k_a) *
            (rho_b b * Delta_b b * (R_act / sig_pi ^ 2) *
               dot M (p_pi p) (psi s_pi)))
    = c_w * k_c *
        sumN B (fun b => rho_b b * Delta_b b * dot N (p_w p) (phi s_w)) +
      c_pi * k_a *
        sumN B
          (fun b =>
             rho_b b * Delta_b b * (R_act / sig_pi ^ 2) *
             dot M (p_pi p) (psi s_pi))
  /\
  ((eta_w / sqrt (INR N)) *
     (k_c * rho * Delta * dot N (p_w p) (phi s_w))
   - sqrt (INR B) * k_w *
     (k_c * rho * Delta * dot N (p_w p) (phi s_w))
   + (eta_pi / sqrt (INR M)) *
     ((k_a * rho * Delta * R_act / sig_pi ^ 2) *
       dot M (p_pi p) (psi s_pi))
   - INR B * c_pi *
     ((k_a * rho * Delta * R_act / sig_pi ^ 2) *
       dot M (p_pi p) (psi s_pi)) = 0).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
  - set (cw_scalar := k_c * rho * Delta * dot N (p_w p) (phi s_w)).
    set (cpi_scalar := (k_a * rho * Delta * R_act / sig_pi ^ 2) *
                         dot M (p_pi p) (psi s_pi)).
    rewrite Hkw.
    assert (HsqB : sqrt (INR B) * sqrt (INR B) = INR B)
      by (apply sqrt_sqrt; lra).
    replace (sqrt (INR B) * (sqrt (INR B) * c_w) * cw_scalar)
      with ((sqrt (INR B) * sqrt (INR B)) * (c_w * cw_scalar)) by ring.
    rewrite HsqB.
    rewrite Hcw, Hcpi.
    field; repeat split; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
