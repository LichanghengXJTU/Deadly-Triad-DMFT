From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_c_w (eta_w B_r sN : R) : R :=
  eta_w / (B_r * sN).

Definition step02_c_pi (eta_pi B_r sM : R) : R :=
  eta_pi / (B_r * sM).

Definition step02_c_eta (eta_f B_r sM : R) : R :=
  eta_f / (B_r * sM).

Definition step02_Fw_vec (rho Delta fstar : R) (phi : Vec) : Vec :=
  fun j => rho * Delta * fstar * phi j.

Definition step02_Fpi_vec (feta rho Delta R_act sig_pi : R) (psi : Vec) : Vec :=
  fun j => feta * rho * Delta * R_act / (sig_pi ^ 2) * psi j.

Definition step02_Feta_vec (iocc gamma rho feta feta_out : R) (psip : Vec) : Vec :=
  fun j => (iocc + gamma * rho * feta - feta_out) * psip j.

Theorem v0210_step02_dirac_embedding_and_td_decomp :
  forall (B_r : R) (N M : nat)
         (eta_w eta_pi eta_f sig_pi rho Delta fstar R_act
          feta feta_out iocc gamma : R)
         (phi psi psip : Vec),
    0 < B_r ->
    0 < INR N ->
    0 < INR M ->
    0 < sig_pi ->
    (forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
       dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (forall (N_td : nat) (gamma_td : R) (phi_td : nat -> Vec)
            (w_td w_R_td : Vec) (s_td snext_td : nat),
       0 < INR N_td ->
       proj_V N_td phi_td w_R_td s_td +
       gamma_td * proj_V N_td phi_td w_td snext_td -
       proj_V N_td phi_td w_td s_td =
       / sqrt (INR N_td) *
       (dot N_td (fun j => w_R_td j - w_td j) (phi_td s_td) +
        gamma_td * dot N_td w_td (phi_td snext_td))) /\
    (sumN N
       (fun j =>
          B_r * step02_c_w eta_w B_r (sqrt (INR N)) *
          step02_Fw_vec rho Delta fstar phi j) +
     sumN M
       (fun j =>
          B_r * step02_c_pi eta_pi B_r (sqrt (INR M)) *
          step02_Fpi_vec feta rho Delta R_act sig_pi psi j) +
     sumN M
       (fun j =>
          B_r * step02_c_eta eta_f B_r (sqrt (INR M)) *
          step02_Feta_vec iocc gamma rho feta feta_out psip j) =
     sumN N
       (fun j =>
          (eta_w / sqrt (INR N)) *
          step02_Fw_vec rho Delta fstar phi j) +
     sumN M
       (fun j =>
          (eta_pi / sqrt (INR M)) *
          step02_Fpi_vec feta rho Delta R_act sig_pi psi j) +
     sumN M
       (fun j =>
          (eta_f / sqrt (INR M)) *
          step02_Feta_vec iocc gamma rho feta feta_out psip j)).
Proof.
  intros B_r N M eta_w eta_pi eta_f sig_pi rho Delta fstar R_act
         feta feta_out iocc gamma phi psi psip HB HN HM Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N_td gamma_td phi_td w_td w_R_td s_td snext_td HN_td.
    exact (eq03_v0001_td_residual_decomp
             N_td gamma_td phi_td w_td w_R_td s_td snext_td HN_td).
  - assert (HBnz : B_r <> 0) by lra.
    assert (Hsig_nz : sig_pi <> 0) by lra.
    assert (HsN : sqrt (INR N) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HsM : sqrt (INR M) <> 0) by
      (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0) by
      (apply Rgt_not_eq; nra).
    assert (HB_sN : B_r * sqrt (INR N) <> 0).
    { intro Hc.
      destruct (Rmult_integral _ _ Hc) as [H1 | H1];
        [contradiction | contradiction]. }
    assert (HB_sM : B_r * sqrt (INR M) <> 0).
    { intro Hc.
      destruct (Rmult_integral _ _ Hc) as [H1 | H1];
        [contradiction | contradiction]. }
    assert (HB_sM_sig : B_r * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { intro Hc.
      destruct (Rmult_integral _ _ Hc) as [H1 | H1];
        [contradiction | contradiction]. }
    assert
      (Hw :
         sumN N
           (fun j =>
              B_r * step02_c_w eta_w B_r (sqrt (INR N)) *
              step02_Fw_vec rho Delta fstar phi j) =
         sumN N
           (fun j =>
              (eta_w / sqrt (INR N)) *
              step02_Fw_vec rho Delta fstar phi j)).
    { apply sumN_ext.
      intros j Hj.
      unfold step02_c_w, step02_Fw_vec.
      field; repeat split; try assumption; try lra; try nra;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    assert
      (Hpi :
         sumN M
           (fun j =>
              B_r * step02_c_pi eta_pi B_r (sqrt (INR M)) *
              step02_Fpi_vec feta rho Delta R_act sig_pi psi j) =
         sumN M
           (fun j =>
              (eta_pi / sqrt (INR M)) *
              step02_Fpi_vec feta rho Delta R_act sig_pi psi j)).
    { apply sumN_ext.
      intros j Hj.
      unfold step02_c_pi, step02_Fpi_vec.
      field; repeat split; try assumption; try lra; try nra;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    assert
      (Heta :
         sumN M
           (fun j =>
              B_r * step02_c_eta eta_f B_r (sqrt (INR M)) *
              step02_Feta_vec iocc gamma rho feta feta_out psip j) =
         sumN M
           (fun j =>
              (eta_f / sqrt (INR M)) *
              step02_Feta_vec iocc gamma rho feta feta_out psip j)).
    { apply sumN_ext.
      intros j Hj.
      unfold step02_c_eta, step02_Feta_vec.
      field; repeat split; try assumption; try lra; try nra;
        try (apply Rgt_not_eq; apply sqrt_lt_R0; lra). }
    rewrite Hw, Hpi, Heta.
    reflexivity.
Qed.
