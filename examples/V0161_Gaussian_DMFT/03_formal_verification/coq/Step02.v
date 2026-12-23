From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0161_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\
  (forall (etaw etap sb B_r Ndim Mdim fnstar rho Delta phis psis R_act sig_pi : R),
     B_r = sb * sb ->
     sb <> 0 ->
     sig_pi <> 0 ->
     0 < Ndim ->
     0 < Mdim ->
     B_r *
       ((etaw / (B_r * sqrt Ndim)) * (fnstar * rho * Delta * phis) +
        (etap / (B_r * sqrt Mdim)) *
          (fnstar * psis * force_pi sig_pi rho Delta R_act))
     + sb * (etaw / (B_r * sqrt Ndim))
     =
     etaw * (fnstar * rho * Delta * phis) / sqrt Ndim +
     etap * (fnstar * psis * force_pi sig_pi rho Delta R_act) / sqrt Mdim +
     etaw / (sb * sqrt Ndim)).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N gamma phi w w_R s s_next HN.
    apply eq03_v0001_td_residual_decomp.
    exact HN.
  - intros etaw etap sb B_r Ndim Mdim fnstar rho Delta phis psis R_act sig_pi
           HB Hsb Hsig HN HM.
    subst B_r.
    unfold force_pi.
    assert (HsN : sqrt Ndim <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (HsM : sqrt Mdim <> 0)
      by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    assert (Hsb2 : sb * sb <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0]; apply Hsb; exact H0. }
    assert (HprodN : sb * sb * sqrt Ndim <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0].
      - apply Rmult_integral in H0.
        destruct H0 as [H0a | H0b].
        + apply Hsb; exact H0a.
        + apply Hsb; exact H0b.
      - apply HsN; exact H0. }
    assert (HprodM : sb * sb * sqrt Mdim <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0].
      - apply Rmult_integral in H0.
        destruct H0 as [H0a | H0b].
        + apply Hsb; exact H0a.
        + apply Hsb; exact H0b.
      - apply HsM; exact H0. }
    assert (HsbN : sb * sqrt Ndim <> 0).
    { intro H.
      apply Rmult_integral in H.
      destruct H as [H0 | H0].
      - apply Hsb; exact H0.
      - apply HsN; exact H0. }
    assert (Hsig2 : sig_pi ^ 2 <> 0) by nra.
    field; repeat split; try assumption; try nra;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
