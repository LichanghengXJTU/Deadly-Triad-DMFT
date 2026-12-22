From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0017_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (eta_w eta_pi sig_pi gamma cw cpi : R)
         (phi psi : nat -> Vec)
         (omega omega_next : Param3)
         (s_seq : nat -> nat)
         (s s_next : nat)
         (rho Delta Ract : nat -> R)
         (rho_s Delta_s Ract_s phi_s psi_s : R)
         (u v : Vec)
         (Fn : Param3 -> R),
    cw = eta_w / (INR B * sqrt (INR N)) ->
    cpi = eta_pi / (INR B * sqrt (INR M)) ->
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    (dirac_eval omega
       (fun om : Param3 =>
          dirac_eval (Fn om) (fun f : R => f)) = Fn omega
     /\
     (proj_V N phi (p_w omega_next) s +
      gamma * proj_V N phi (p_w omega) s_next -
      proj_V N phi (p_w omega) s =
      / sqrt (INR N) *
        (dot N (fun j : nat => p_w omega_next j - p_w omega j) (phi s) +
         gamma * dot N (p_w omega) (phi s_next)))
     /\
     (dot N (fun j : nat =>
        sumN B (fun b : nat =>
          cw * rho b * Delta b * phi (s_seq b) j)) u =
      sumN B (fun b : nat =>
        cw * rho b * Delta b * dot N (phi (s_seq b)) u))
     /\
     (dot M (fun j : nat =>
        sumN B (fun b : nat =>
          cpi * force_pi sig_pi (rho b) (Delta b) (Ract b) *
          psi (s_seq b) j)) v =
      sumN B (fun b : nat =>
        cpi * force_pi sig_pi (rho b) (Delta b) (Ract b) *
        dot M (psi (s_seq b)) v))
     /\
     (sqrt (INR B) * cw +
      (sqrt (INR B) * cw / sqrt (INR B)) * rho_s * Delta_s * phi_s +
      cpi * rho_s * Delta_s * Ract_s * psi_s / sig_pi ^ 2 =
      eta_w / (sqrt (INR B) * sqrt (INR N)) +
      eta_w * rho_s * Delta_s * phi_s / (INR B * sqrt (INR N)) +
      eta_pi * rho_s * Delta_s * Ract_s * psi_s /
        (INR B * sqrt (INR M) * sig_pi ^ 2))).
Proof.
  intros N M B eta_w eta_pi sig_pi gamma cw cpi phi psi
         omega omega_next s_seq s s_next rho Delta Ract
         rho_s Delta_s Ract_s phi_s psi_s u v Fn
         Hcw Hcpi HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi (p_w omega) (p_w omega_next)
             s s_next HN).
  - unfold dot.
    apply eq_trans with
      (sumN N (fun j : nat => sumN B (fun b : nat =>
         (cw * rho b * Delta b * phi (s_seq b) j) * u j))).
    + apply sumN_ext; intros j Hj.
      rewrite <- sumN_scale_r.
      apply sumN_ext; intros b Hb.
      ring.
    + rewrite sumN_comm.
      apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring.
  - unfold dot.
    apply eq_trans with
      (sumN M (fun j : nat => sumN B (fun b : nat =>
         (cpi * force_pi sig_pi (rho b) (Delta b) (Ract b) *
          psi (s_seq b) j) * v j))).
    + apply sumN_ext; intros j Hj.
      rewrite <- sumN_scale_r.
      apply sumN_ext; intros b Hb.
      ring.
    + rewrite sumN_comm.
      apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring.
  - rewrite Hcw, Hcpi.
    set (sb := sqrt (INR B)).
    set (sN := sqrt (INR N)).
    set (sM := sqrt (INR M)).
    assert (HsqB : sb * sb = INR B)
      by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hnz_sb : sb <> 0)
      by (unfold sb; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hnz_sN : sN <> 0)
      by (unfold sN; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hnz_sM : sM <> 0)
      by (unfold sM; apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hnz_sig : sig_pi <> 0) by lra.
    assert (Hnz_sig2 : sig_pi ^ 2 <> 0) by nra.
    assert (Hnz_sb_sN : sb * sN <> 0)
      by (apply Rmult_integral_contrapositive; split; assumption).
    assert (Hnz_sb_sM : sb * sM <> 0)
      by (apply Rmult_integral_contrapositive; split; assumption).
    assert (Hnz_sb_sb_sN : sb * sb * sN <> 0)
      by (apply Rmult_integral_contrapositive; split;
          [apply Rmult_integral_contrapositive; split; assumption | assumption]).
    assert (Hnz_sb_sb_sM : sb * sb * sM <> 0)
      by (apply Rmult_integral_contrapositive; split;
          [apply Rmult_integral_contrapositive; split; assumption | assumption]).
    assert (Hnz_sb_sb_sM_sig : sb * sb * sM * sig_pi ^ 2 <> 0)
      by (apply Rmult_integral_contrapositive; split; assumption).
    rewrite <- HsqB.
    field; repeat split; assumption.
Qed.
