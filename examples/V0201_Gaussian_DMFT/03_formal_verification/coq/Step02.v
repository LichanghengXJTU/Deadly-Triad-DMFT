From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0201_step02_dirac_embedding_and_td_decomp :
  forall (N M Bnat : nat)
         (gamma eta_w eta_pi c_w c_pi k_w k_pi : R)
         (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (fw fpi : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bnat ->
    c_w = eta_w / (INR Bnat * sqrt (INR N)) ->
    c_pi = eta_pi / (INR Bnat * sqrt (INR M)) ->
    k_w = sqrt (INR Bnat) * c_w ->
    k_pi = sqrt (INR Bnat) * c_pi ->
    (dirac_eval s (fun s1 : nat =>
        dirac_eval s_next (fun s2 : nat =>
          proj_V N phi w_R s1 - proj_V N phi w s2))
       = proj_V N phi w_R s - proj_V N phi w s_next)
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
          (dot N (fun j : nat => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\
    (c_w * sumN Bnat fw = k_w * (sumN Bnat fw / sqrt (INR Bnat)))
    /\
    (c_pi * sumN Bnat fpi = k_pi * (sumN Bnat fpi / sqrt (INR Bnat))).
Proof.
  intros N M Bnat gamma eta_w eta_pi c_w c_pi k_w k_pi
         phi w w_R s s_next fw fpi
         HN HM HB Hcw Hcpi Hkw Hkpi.
  assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsB : 0 < sqrt (INR Bnat)) by (apply sqrt_lt_R0; lra).
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination nat nat s
             (fun (_ : nat) => s_next)
             (fun (s1 : nat) (s2 : nat) =>
                proj_V N phi w_R s1 - proj_V N phi w s2)).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hkw, Hcw.
    field; repeat split; try assumption;
      try (apply Rgt_not_eq; nra); try nra; try lra.
  - rewrite Hkpi, Hcpi.
    field; repeat split; try assumption;
      try (apply Rgt_not_eq; nra); try nra; try lra.
Qed.
