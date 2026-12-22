From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0064_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (HN : 0 < INR N) (HM : 0 < INR M)
         (sB etaw etap etaf sigpi feta fstar rho Delta Ract phis psi iocc fetap psip : R)
         (HsB : 0 < sB) (Hsig : sigpi <> 0),
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next))) /\
    (((sB * (etaw / ((sB * sB) * sqrt (INR N)))) * feta * rho * Delta * phis
      + (sB * (etap / ((sB * sB) * sqrt (INR M)))) * fstar * rho * Delta *
          (Ract / (sigpi ^ 2)) * psi
      + (sB * (etaf / ((sB * sB) * sqrt (INR M)))) *
          (iocc + gamma * rho * feta - fetap) * psip)
     =
     (1 / sB) *
       ((etaw / sqrt (INR N)) * feta * rho * Delta * phis
        + (etap / sqrt (INR M)) * fstar * rho * Delta *
            (Ract / (sigpi ^ 2)) * psi
        + (etaf / sqrt (INR M)) *
            (iocc + gamma * rho * feta - fetap) * psip)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next HN HM
         sB etaw etap etaf sigpi feta fstar rho Delta Ract phis psi iocc fetap psip
         HsB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp. exact HN.
  - assert (HposN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; exact HN).
    assert (HposM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM).
    assert (HsN : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HposN).
    assert (HsM : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HposM).
    assert (HsB_nz : sB <> 0) by (apply Rgt_not_eq; exact HsB).
    assert (HsB2pos : 0 < sB * sB)
      by (apply Rmult_lt_0_compat; exact HsB).
    assert (HsB2_nz : sB * sB <> 0) by (apply Rgt_not_eq; exact HsB2pos).
    assert (HdN : (sB * sB) * sqrt (INR N) <> 0).
    { apply Rgt_not_eq.
      apply Rmult_lt_0_compat; [exact HsB2pos | exact HposN]. }
    assert (HdM : (sB * sB) * sqrt (INR M) <> 0).
    { apply Rgt_not_eq.
      apply Rmult_lt_0_compat; [exact HsB2pos | exact HposM]. }
    assert (Hsig2_nz : sigpi ^ 2 <> 0).
    { intro Hsq.
      replace (sigpi ^ 2) with (sigpi * sigpi) in Hsq by ring.
      destruct (Rmult_integral sigpi sigpi Hsq) as [H0 | H0]; contradiction. }
    field; repeat match goal with |- _ /\ _ => split end;
      try lra; try nra; try assumption;
      try exact HposN; try exact HposM;
      try exact HsN; try exact HsM; try exact HsB_nz;
      try exact HsB2_nz; try exact HdN; try exact HdM;
      try exact Hsig2_nz;
      try (apply Rgt_not_eq; nra);
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
