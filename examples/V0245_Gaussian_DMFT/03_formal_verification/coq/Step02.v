From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_scale_vec (c : R) (v : Vec) : Vec := fun j => c * v j.

Definition step02_c_pi (eta_pi : R) (B_batch M : nat) : R :=
  eta_pi / (INR B_batch * sqrt (INR M)).

Theorem v0245_step02_dirac_embedding_and_td_decomp :
  forall (N M B_batch : nat)
         (gamma sig_pi rho Delta_act R_act eta_pi : R)
         (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (P : Param3),
    0 < INR N ->
    0 < INR B_batch ->
    0 < INR M ->
    sig_pi <> 0 ->
    dirac_eval s (fun y1 => dirac_eval y1 (fun y2 =>
      proj_V N phi (step02_scale_vec (force_pi sig_pi rho Delta_act R_act) (p_pi P)) y2)) =
      proj_V N phi (step02_scale_vec (force_pi sig_pi rho Delta_act R_act) (p_pi P)) s /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (dot N (step02_scale_vec (force_pi sig_pi rho Delta_act R_act) (p_pi P)) (phi s) =
      force_pi sig_pi rho Delta_act R_act * dot N (p_pi P) (phi s)) /\
    (dot N (step02_scale_vec 0 (p_mu P)) (phi s) = 0) /\
    (step02_c_pi eta_pi B_batch M * force_pi sig_pi rho Delta_act R_act =
      eta_pi * (rho * Delta_act * R_act) / (INR B_batch * sqrt (INR M) * (sig_pi ^ 2))).
Proof.
  intros N M B_batch gamma sig_pi rho Delta_act R_act eta_pi phi w w_R s s_next P HN HB HM Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq06_dirac_embedding_elimination.
  - apply (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot, step02_scale_vec.
    transitivity (sumN N (fun j => force_pi sig_pi rho Delta_act R_act * (p_pi P j * phi s j))).
    + apply sumN_ext; intros j Hj; ring.
    + apply sumN_scale_l.
  - unfold dot, step02_scale_vec.
    transitivity (sumN N (fun j => 0 * (p_mu P j * phi s j))).
    + apply sumN_ext; intros j Hj; ring.
    + rewrite sumN_scale_l; ring.
  - assert (HBNz : INR B_batch <> 0) by (apply Rgt_not_eq; lra).
    assert (HMsqrt : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
    assert (Hsq : sig_pi ^ 2 <> 0).
    { intro Hzero. apply Hsig. nra. }
    assert (Hprod : INR B_batch * sqrt (INR M) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero. destruct Hzero as [Hb | Hs].
      - apply HBNz; exact Hb.
      - apply HMsqrt; exact Hs. }
    assert (Hprod2 : INR B_batch * sqrt (INR M) * (sig_pi ^ 2) <> 0).
    { intro Hzero. apply Rmult_integral in Hzero. destruct Hzero as [Hp | Hq].
      - apply Hprod; exact Hp.
      - apply Hsq; exact Hq. }
    unfold step02_c_pi, force_pi.
    field; repeat split; try assumption.
Qed.
