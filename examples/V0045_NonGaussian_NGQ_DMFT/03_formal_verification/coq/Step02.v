From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0045_ngq_step02_dirac_and_kesten_step :
  forall (inext gamma rho F c_i c_j u_i u_j v_i v_j tau
          QDelta kc ka phiX psiX Ract sigpi Ndim Mdim : R),
    0 < Ndim ->
    0 < Mdim ->
    sigpi <> 0 ->
    (let dirac_eval := fun (f : R -> R) (x : R) => f x in
       dirac_eval
         (fun Delta : R =>
            rho * Delta *
              (kc * phiX / sqrt Ndim +
               ka * Ract * psiX / (sigpi ^ 2 * sqrt Mdim))) QDelta =
       kc * (rho * QDelta) * phiX / sqrt Ndim +
       ka * (rho * QDelta * Ract / sigpi ^ 2) * psiX / sqrt Mdim) /\
    (let F_next := inext + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next ^ 2 =
        inext ^ 2 + 2 * gamma * inext * rho * F +
        (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
     (c_next_i * F_next =
        (c_i + u_i) * inext +
        ((c_i + u_i) * gamma * rho + v_i * inext) * F +
        (v_i * gamma * rho) * (F ^ 2)) /\
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * (F ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon))).
Proof.
  intros inext gamma rho F c_i c_j u_i u_j v_i v_j tau
         QDelta kc ka phiX psiX Ract sigpi Ndim Mdim HN HM Hsig.
  assert (Hsig2 : sigpi ^ 2 <> 0).
  { intro H. apply Hsig. nra. }
  assert (HsNroot : sqrt Ndim <> 0).
  { apply Rgt_not_eq, sqrt_lt_R0. lra. }
  assert (HsMroot : sqrt Mdim <> 0).
  { apply Rgt_not_eq, sqrt_lt_R0. lra. }
  assert (Hprod : sigpi ^ 2 * sqrt Mdim <> 0).
  { intro H.
    destruct (Rmult_integral (sigpi ^ 2) (sqrt Mdim) H) as [H1 | H2].
    - apply Hsig2. exact H1.
    - apply HsMroot. exact H2. }
  repeat match goal with |- _ /\ _ => split end.
  - simpl.
    field; repeat match goal with |- _ /\ _ => split end;
      try assumption; try lra; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
  - exact (eq39_kesten_emphatic_trace_step_and_supercritical_l2
             inext gamma rho F c_i c_j u_i u_j v_i v_j tau).
Qed.
