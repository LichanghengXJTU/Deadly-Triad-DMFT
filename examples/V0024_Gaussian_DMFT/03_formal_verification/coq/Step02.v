From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0024_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N B M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (q : Param3)
         (eta_w eta_pi sig_pi rho Delta R_act k_a psi : R),
    0 < INR N ->
    0 < INR B ->
    0 < INR M ->
    sig_pi <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    dot N (fun _ : nat => 0) (p_mu q) = 0 /\
    (k_a * force_pi sig_pi rho Delta R_act * psi * sig_pi ^ 2 =
     k_a * rho * Delta * R_act * psi) /\
    (eta_w / (sqrt (INR B) * sqrt (INR N)) -
     sqrt (INR B) * (eta_w / (INR B * sqrt (INR N))) +
     (eta_pi / (INR B * sqrt (INR M))) * INR B * sqrt (INR M) - eta_pi = 0).
Proof.
  intros Y1 Y2 t1 t2 G N B M gamma phi w w_R s s_next q
         eta_w eta_pi sig_pi rho Delta R_act k_a psi HN HB HM Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot.
    transitivity (sumN N (fun _ : nat => 0)).
    + apply sumN_ext.
      intros j Hj.
      simpl; ring.
    + apply sumN_zero.
  - unfold force_pi.
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; simpl in H; nra).
    field; repeat split; try assumption; try lra; try nra.
  - set (sb := sqrt (INR B)).
    set (sn := sqrt (INR N)).
    set (sm := sqrt (INR M)).
    assert (Hsb_sq : sb * sb = INR B) by (unfold sb; apply sqrt_sqrt; lra).
    assert (Hsb_pos : 0 < sb) by (unfold sb; apply sqrt_lt_R0; lra).
    assert (Hsn_pos : 0 < sn) by (unfold sn; apply sqrt_lt_R0; lra).
    assert (Hsm_pos : 0 < sm) by (unfold sm; apply sqrt_lt_R0; lra).
    assert (Hsb_nz : sb <> 0) by (intro H; lra).
    assert (Hsn_nz : sn <> 0) by (intro H; lra).
    assert (Hsm_nz : sm <> 0) by (intro H; lra).
    assert (Hsb_sb_nz : sb * sb <> 0).
    { intro H.
      destruct (Rmult_integral _ _ H) as [H0|H0]; exact (Hsb_nz H0). }
    assert (Hsb_sn_nz : sb * sn <> 0).
    { intro H.
      destruct (Rmult_integral _ _ H) as [H0|H0].
      - exact (Hsb_nz H0).
      - exact (Hsn_nz H0). }
    assert (Hsb_sb_sn_nz : (sb * sb) * sn <> 0).
    { intro H.
      destruct (Rmult_integral _ _ H) as [H0|H0].
      - exact (Hsb_sb_nz H0).
      - exact (Hsn_nz H0). }
    assert (Hsb_sb_sm_nz : (sb * sb) * sm <> 0).
    { intro H.
      destruct (Rmult_integral _ _ H) as [H0|H0].
      - exact (Hsb_sb_nz H0).
      - exact (Hsm_nz H0). }
    rewrite <- Hsb_sq.
    assert (Halpha : eta_w / (sb * sn) - sb * (eta_w / (sb * sb * sn)) = 0).
    { field; repeat split; assumption. }
    assert (Hbeta : (eta_pi / (sb * sb * sm)) * (sb * sb) * sm = eta_pi).
    { field; repeat split; assumption. }
    rewrite Halpha, Hbeta.
    ring.
Qed.
