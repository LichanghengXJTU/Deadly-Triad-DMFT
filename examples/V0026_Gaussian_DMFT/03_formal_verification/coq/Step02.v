From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0026_step02_dirac_embedding_and_td_decomp :
  forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (B M kc cw cpi ceta kw feta rho Delta phis psi Rval sigpi etan Fmu inext fetap psisp cmu : R),
    0 < B ->
    0 < INR N ->
    sigpi <> 0 ->
    0 < M ->
    kw = sqrt B * cw ->
    feta = 1 + etan * psi / sqrt M ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ (kw * kc * rho * Delta * phis
          + cpi * feta * rho * Delta * Rval * psi / sigpi ^ 2
          + ceta * (inext + gamma * rho * feta - fetap) * psisp
          + cmu * Fmu =
        sqrt B * cw * kc * rho * Delta * phis
          + cpi * (1 + etan * psi / sqrt M) * rho * Delta * Rval * psi / sigpi ^ 2
          + ceta * (inext * psisp + gamma * rho * feta * psisp - fetap * psisp)
          + cmu * Fmu).
Proof.
  intros N gamma phi w w_R s s_next Y1 Y2 t1 t2 G
         B M kc cw cpi ceta kw feta rho Delta phis psi Rval sigpi etan Fmu
         inext fetap psisp cmu HB HN Hsig HM Hkw Hfeta.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (Hsig2 : sigpi ^ 2 <> 0).
      { intro Hsq. apply Hsig. nra. }
      assert (Hsig_mul : sigpi * sigpi <> 0).
      { intro Hmul. apply Hsig. nra. }
      assert (HsqrtM : sqrt M <> 0).
      { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
      subst kw.
      subst feta.
      field; try exact Hsig2; try exact Hsig_mul; try exact Hsig;
        try exact HsqrtM; try exact HM;
        try (intro H; apply HsqrtM; symmetry; exact H);
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra);
        try (apply sqrt_lt_R0; lra);
        try nra; try lra.
Qed.
