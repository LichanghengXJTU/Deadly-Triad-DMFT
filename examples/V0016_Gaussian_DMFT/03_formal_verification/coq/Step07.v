From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Definition v0016_step07_pair_action
  (B lH lU lQ H h U r Q F : R) : R :=
  (B / 2) * lH * (H - h) + B * lU * (U - r) + (B / 2) * lQ * (Q - F).

Definition v0016_step07_pair_total
  (B lH dlH lU dlU lQ dlQ H h U r Q F t : R) : R :=
  (B / 2) * (lH + t * dlH) * (H - h) +
  B * (lU + t * dlU) * (U - r) +
  (B / 2) * (lQ + t * dlQ) * (Q - F).

Definition v0016_step07_pair_gateaux
  (B dlH dlU dlQ H h U r Q F : R) : R :=
  (B / 2) * dlH * (H - h) + B * dlU * (U - r) + (B / 2) * dlQ * (Q - F).

Definition v0016_step07_kernel_projection
  (n p11 p12 p21 p22 c1 c2 : R) : R :=
  (1 / n) * (p11 * (p11 * c1 + p21 * c2) + p12 * (p12 * c1 + p22 * c2)).

Definition v0016_step07_kernel_rhs
  (n p11 p12 p21 p22 c1 c2 : R) : R :=
  ((1 / n) * (p11 * p11 + p12 * p12)) * c1 +
  ((1 / n) * (p11 * p21 + p12 * p22)) * c2.

Definition v0016_step07_Z (lambda z : R) : R := 1 + lambda * z.

Lemma v0016_step07_gateaux_linear :
  forall B lH dlH lU dlU lQ dlQ H h U r Q F t : R,
    v0016_step07_pair_total B lH dlH lU dlU lQ dlQ H h U r Q F t =
    v0016_step07_pair_total B lH dlH lU dlU lQ dlQ H h U r Q F 0 +
    t * v0016_step07_pair_gateaux B dlH dlU dlQ H h U r Q F.
Proof.
  intros.
  unfold v0016_step07_pair_total, v0016_step07_pair_gateaux.
  ring.
Qed.

Lemma v0016_step07_pair_action_zero :
  forall B lH lU lQ H h U r Q F : R,
    lH = 0 -> lU = 0 -> lQ = 0 ->
    v0016_step07_pair_action B lH lU lQ H h U r Q F = 0.
Proof.
  intros.
  unfold v0016_step07_pair_action.
  subst.
  ring.
Qed.

Lemma v0016_step07_kernel_span_projection :
  forall n p11 p12 p21 p22 c1 c2 : R,
    v0016_step07_kernel_projection n p11 p12 p21 p22 c1 c2 =
    v0016_step07_kernel_rhs n p11 p12 p21 p22 c1 c2.
Proof.
  intros.
  unfold v0016_step07_kernel_projection, v0016_step07_kernel_rhs.
  set (k := (1 / n)).
  ring.
Qed.

Lemma v0016_step07_collective_pair_zero :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H.
  simpl in H.
  destruct H as [Htraj [Hpair Hac]].
  exact Hpair.
Qed.

Theorem v0016_step07_causal_saddle_reduction :
  forall
    (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (h dH H_star F_ac dQ Q_star z_slope
     dU U_star dLH Lambda_H dLQ Lambda_Q
     lH lU lQ rval
     dV V_w Kphi c_w dM m_pi Kpsi c_pi dF f_eta c_eta
     dcmu c_mu deta eta_mu dtheta theta_mu_n theta_mu_n1
     n p11 p12 p21 p22 c1 c2 : R),
    H_star = h + dH ->
    dH = 0 ->
    Q_star = F_ac + dQ ->
    dQ = 0 ->
    U_star = 0 + dU ->
    dU = 0 ->
    Lambda_H = 0 + dLH ->
    dLH = 0 ->
    Lambda_Q = 0 + dLQ ->
    dLQ = 0 ->
    lH = 0 ->
    lU = 0 ->
    lQ = 0 ->
    V_w = Kphi * c_w + dV ->
    dV = 0 ->
    m_pi = Kpsi * c_pi + dM ->
    dM = 0 ->
    f_eta = 1 + Kpsi * c_eta + dF ->
    dF = 0 ->
    c_mu = 0 + dcmu ->
    dcmu = 0 ->
    eta_mu = 0 + deta ->
    deta = 0 ->
    theta_mu_n1 = theta_mu_n + dtheta ->
    dtheta = 0 ->
    H_star = h /\ 
    Q_star = F_ac /\ 
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\ 
    v0016_step07_pair_action B_r lH lU lQ H_star h U_star rval Q_star F_ac = 0 /\ 
    v0016_step07_Z 0 z_slope = 1 /\ 
    U_star = 0 /\ 
    Lambda_H = 0 /\ 
    Lambda_Q = 0 /\ 
    V_w = Kphi * c_w /\ 
    m_pi = Kpsi * c_pi /\ 
    f_eta = 1 + Kpsi * c_eta /\ 
    c_mu = 0 /\ 
    eta_mu = 0 /\ 
    theta_mu_n1 = theta_mu_n /\ 
    v0016_step07_kernel_projection n p11 p12 p21 p22 c1 c2 =
    v0016_step07_kernel_rhs n p11 p12 p21 p22 c1 c2.
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat
         h dH H_star F_ac dQ Q_star z_slope
         dU U_star dLH Lambda_H dLQ Lambda_Q
         lH lU lQ rval
         dV V_w Kphi c_w dM m_pi Kpsi c_pi dF f_eta c_eta
         dcmu c_mu deta eta_mu dtheta theta_mu_n theta_mu_n1
         n p11 p12 p21 p22 c1 c2
         H_H H_dH H_Q H_dQ H_U H_dU H_LH H_dLH H_LQ H_dLQ
         H_lH H_lU H_lQ
         H_V H_dV H_m H_dM H_f H_dF
         H_cmu H_dcmu H_eta H_deta H_theta H_dtheta.
  repeat split.
  - rewrite H_H, H_dH. ring.
  - rewrite H_Q, H_dQ. ring.
  - exact (v0016_step07_collective_pair_zero
             N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
             yD ytau Fw Fpi Fmu
             Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
             LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  - apply v0016_step07_pair_action_zero; assumption.
  - unfold v0016_step07_Z. ring.
  - rewrite H_U, H_dU. ring.
  - rewrite H_LH, H_dLH. ring.
  - rewrite H_LQ, H_dLQ. ring.
  - rewrite H_V, H_dV. ring.
  - rewrite H_m, H_dM. ring.
  - rewrite H_f, H_dF. ring.
  - rewrite H_cmu, H_dcmu. ring.
  - rewrite H_eta, H_deta. ring.
  - rewrite H_theta, H_dtheta. ring.
  - apply v0016_step07_kernel_span_projection.
Qed.
