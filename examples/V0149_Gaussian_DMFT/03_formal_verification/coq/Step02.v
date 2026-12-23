From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0149_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (HN : 0 < INR N)
         (sig_pi rho Delta R_act psi phi_s B M eta_pi eta_w cw cpi kw Fw Fpi : R)
         (c_mu theta_pi theta_mu theta_mu_next eta_mu Fmu : R)
         (HB : 0 < B) (HM : 0 < M) (Hsig : sig_pi <> 0)
         (Hcw : cw = eta_w / (B * sqrt (INR N)))
         (Hkw : kw = sqrt B * cw)
         (Hcpi : cpi = eta_pi / (B * sqrt M))
         (HFw : Fw = rho * Delta * phi_s)
         (HFpi : Fpi = force_pi sig_pi rho Delta R_act * psi)
         (Hcmu : c_mu = eta_mu)
         (HFmu : Fmu = theta_pi - theta_mu)
         (Hmu : theta_mu_next = theta_mu + eta_mu * (theta_pi - theta_mu)),
  dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) = G t1 (t2 t1) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
   / sqrt (INR N) * (dot N (fun j : nat => w_R j - w j) (phi s) +
                     gamma * dot N w (phi s_next))) /\
  (kw * Fw / sqrt B + cpi * Fpi - cw * Fw =
   eta_pi * rho * Delta * R_act * psi / (B * sqrt M * sig_pi ^ 2)) /\
  (theta_mu_next - theta_mu = c_mu * Fmu).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - subst kw; subst cpi; subst Fw; subst Fpi.
    unfold force_pi.
    assert (HBnz : B <> 0) by (apply Rgt_not_eq; lra).
    assert (HMnz : M <> 0) by (apply Rgt_not_eq; lra).
    assert (HsBnz : sqrt B <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (HsMnz : sqrt M <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (Hsig2 : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring.
      intro H0; apply Rmult_integral in H0; destruct H0 as [H1 | H2]; contradiction. }
    assert (HBsM : B * sqrt M <> 0).
    { intro H0; apply Rmult_integral in H0; destruct H0 as [H1 | H2]; contradiction. }
    assert (Hprod : B * sqrt M * sig_pi ^ 2 <> 0).
    { intro H0; apply Rmult_integral in H0; destruct H0 as [H1 | H2].
      - exact (HBsM H1).
      - exact (Hsig2 H2). }
    field; repeat split; try assumption; try lra; try nra;
      try (apply Rgt_not_eq; lra);
      try ((apply Rgt_not_eq; apply sqrt_lt_R0); lra).
  - rewrite Hmu, <- HFmu, Hcmu. ring.
Qed.
