From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0252_step02_dirac_embedding_and_td_decomp :
  forall (P : Param3) (N M Bbatch : nat)
         (gamma etaw etapi sig_pi rho Delta R_act fw fpi vphi vpsi : R)
         (phi psi : nat -> Vec) (w_R : Vec)
         (s s_next : nat)
         (t1 : R) (t2 : R -> R) (G : R -> R -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR Bbatch ->
    0 < sig_pi ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) )
    /\ ( proj_V N phi w_R s
         + gamma * proj_V N phi (p_w P) s_next
         - proj_V N phi (p_w P) s
         = / sqrt (INR N) *
           (dot N (fun j => w_R j - p_w P j) (phi s)
            + gamma * dot N (p_w P) (phi s_next)) )
    /\ ( (etaw / (INR Bbatch * sqrt (INR N))) * INR Bbatch
         * (fw * rho * Delta * vphi)
         = etaw * fw * rho * Delta * vphi / sqrt (INR N) )
    /\ ( (etapi / (INR Bbatch * sqrt (INR M))) * INR Bbatch
         * (fpi * force_pi sig_pi rho Delta R_act * vpsi)
         = etapi * fpi * (rho * Delta * R_act / sig_pi ^ 2) * vpsi / sqrt (INR M) )
    /\ ( dot M (fun j => p_pi P j + p_mu P j) (psi s)
         = dot M (p_pi P) (psi s) + dot M (p_mu P) (psi s) ).
Proof.
  intros P N M Bbatch gamma etaw etapi sig_pi rho Delta R_act fw fpi vphi vpsi phi psi w_R s s_next t1 t2 G HN HM HB Hsig.

  assert (HsqrtN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
  assert (HsqrtN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HsqrtN_pos).
  assert (HBN : INR Bbatch <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HprodN_pos : 0 < INR Bbatch * sqrt (INR N))
    by (apply Rmult_lt_0_compat; [exact HB | exact HsqrtN_pos]).
  assert (HprodN : INR Bbatch * sqrt (INR N) <> 0)
    by (apply Rgt_not_eq; exact HprodN_pos).

  assert (HsqrtM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
  assert (HsqrtM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsqrtM_pos).
  assert (HprodM_pos : 0 < INR Bbatch * sqrt (INR M))
    by (apply Rmult_lt_0_compat; [exact HB | exact HsqrtM_pos]).
  assert (HprodM : INR Bbatch * sqrt (INR M) <> 0)
    by (apply Rgt_not_eq; exact HprodM_pos).

  assert (Hsig_nz : sig_pi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsig2_pos : 0 < sig_pi ^ 2) by nra.
  assert (Hsig2_nz : sig_pi ^ 2 <> 0) by (apply Rgt_not_eq; exact Hsig2_pos).
  assert (HprodM2_pos : 0 < INR Bbatch * sqrt (INR M) * sig_pi ^ 2)
    by (apply Rmult_lt_0_compat; [exact HprodM_pos | exact Hsig2_pos]).
  assert (HprodM2 : INR Bbatch * sqrt (INR M) * sig_pi ^ 2 <> 0)
    by (apply Rgt_not_eq; exact HprodM2_pos).

  repeat match goal with
         | |- _ /\ _ => split
         end.

  - exact (eq06_dirac_embedding_elimination t1 t2 G).

  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w P) w_R s s_next HN).

  - field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - unfold force_pi;
      field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).

  - unfold dot.
    rewrite <- (sumN_plus M (fun j => p_pi P j * psi s j) (fun j => p_mu P j * psi s j)).
    apply sumN_ext; intros; ring.
Qed.
