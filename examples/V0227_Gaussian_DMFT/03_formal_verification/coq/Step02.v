From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0227_step02_dirac_embedding_and_td_decomp :
  forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (p : Param3) (w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_mu B sig_pi rho Delta R_act : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    sig_pi <> 0 ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p_w p) s_next - proj_V N phi (p_w p) s =
     / sqrt (INR N) * (dot N (fun j => w_R j - p_w p j) (phi s) +
                       gamma * dot N (p_w p) (phi s_next))) /\
    force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2) /\
    ((eta_w / (B * sqrt (INR N))) * (B * dot N (p_w p) (phi s)) +
     (eta_pi / (B * sqrt (INR M))) * (B * force_pi sig_pi rho Delta R_act)
     = eta_w * dot N (p_w p) (phi s) / sqrt (INR N) +
       eta_pi * (rho * Delta * R_act) / (sqrt (INR M) * sig_pi ^ 2)) /\
    sumN M (fun j => (1 - eta_mu) * p_mu p j + eta_mu * p_pi p j) =
       (1 - eta_mu) * sumN M (p_mu p) + eta_mu * sumN M (p_pi p).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi p w_R s s_next eta_w eta_pi eta_mu B sig_pi rho Delta R_act HN HM HB Hsig.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p_w p) w_R s s_next HN).
  - unfold force_pi. reflexivity.
  - unfold force_pi.
    assert (HNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
    assert (HMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
    assert (HNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HNpos).
    assert (HMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HMpos).
    assert (HBnz : B <> 0) by lra.
    assert (Hsig_prod : sig_pi * sig_pi <> 0).
    { apply Rmult_integral_contrapositive. split; exact Hsig. }
    assert (Hsig2nz : sig_pi ^ 2 <> 0).
    { replace (sig_pi ^ 2) with (sig_pi * sig_pi) by ring. exact Hsig_prod. }
    assert (HBsqrtN_nz : B * sqrt (INR N) <> 0).
    { apply Rmult_integral_contrapositive. split; [exact HBnz | exact HNnz]. }
    assert (HBsqrtM_nz : B * sqrt (INR M) <> 0).
    { apply Rmult_integral_contrapositive. split; [exact HBnz | exact HMnz]. }
    assert (HsqrtMsig2_nz : sqrt (INR M) * sig_pi ^ 2 <> 0).
    { apply Rmult_integral_contrapositive. split; [exact HMnz | exact Hsig2nz]. }
    assert (Hden2_nz : B * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { apply Rmult_integral_contrapositive. split; [exact HBsqrtM_nz | exact Hsig2nz]. }
    assert (Hden2_alt_nz : B * (sqrt (INR M) * sig_pi ^ 2) <> 0).
    { apply Rmult_integral_contrapositive. split; [exact HBnz | exact HsqrtMsig2_nz]. }
    field; repeat split; assumption.
  - rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
