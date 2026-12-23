From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0204_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi Bbatch kc ka rho Delta R_act sig_pi : R)
         (phi_vec psi_vec : Vec)
         (HN : 0 < INR N) (HM : 0 < INR M)
         (HB : Bbatch <> 0) (HSp : sig_pi <> 0),
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (dirac_eval s (fun sb =>
        (eta_w / (Bbatch * sqrt (INR N))) * kc * rho * Delta *
        proj_V N phi w_R sb) =
      eta_w * kc * rho * Delta * proj_V N phi w_R s /
        (Bbatch * sqrt (INR N))) /\
    (dirac_eval s (fun sb =>
        (eta_pi / (Bbatch * sqrt (INR M))) * ka *
        force_pi sig_pi rho Delta R_act * dot M psi_vec psi_vec) =
      eta_pi * ka * rho * Delta * R_act * dot M psi_vec psi_vec /
        (Bbatch * sqrt (INR M) * sig_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         eta_w eta_pi Bbatch kc ka rho Delta R_act sig_pi
         phi_vec psi_vec HN HM HB HSp.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (HsqrtN : sqrt (INR N) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBN : Bbatch * sqrt (INR N) <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HB | exact HsqrtN]. }
    unfold dirac_eval; cbn.
    field; repeat split; assumption.
  - assert (HsqrtM : sqrt (INR M) <> 0).
    { apply Rgt_not_eq, sqrt_lt_R0; lra. }
    assert (HBM : Bbatch * sqrt (INR M) <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HB | exact HsqrtM]. }
    assert (HSp2 : sig_pi ^ 2 <> 0).
    { intro H; apply HSp; nra. }
    assert (HDen : Bbatch * sqrt (INR M) * sig_pi ^ 2 <> 0).
    { apply Rmult_integral_contrapositive; split; [exact HBM | exact HSp2]. }
    unfold dirac_eval, force_pi; cbn.
    field; repeat split; assumption.
Qed.
