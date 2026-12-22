From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w Bbatch : R) (N : nat) : R :=
  eta_w / (Bbatch * sqrt (INR N)).

Definition Step02_cp (eta_pi Bbatch : R) (M : nat) : R :=
  eta_pi / (Bbatch * sqrt (INR M)).

Definition Step02_ce (eta_f Bbatch : R) (M : nat) : R :=
  eta_f / (Bbatch * sqrt (INR M)).

Theorem v0078_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (eta_w eta_pi eta_f Bbatch sig_pi kc rho Delta R_act : R)
         (phis psisp isrc fetaP ka : R),
    0 < INR N ->
    0 < INR M ->
    Bbatch <> 0 ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) +
           gamma * dot N w (phi s_next)))
    /\ (Step02_cw eta_w Bbatch N * (kc * rho * Delta * phis) =
        eta_w * kc * rho * Delta * phis / (Bbatch * sqrt (INR N)))
    /\ (Step02_cp eta_pi Bbatch M * force_pi sig_pi rho Delta R_act =
        eta_pi * rho * Delta * R_act /
          (Bbatch * sqrt (INR M) * sig_pi ^ 2))
    /\ (Step02_ce eta_f Bbatch M *
          ((isrc + gamma * rho * ka - fetaP) * psisp) =
        eta_f * (isrc * psisp + gamma * rho * ka * psisp - fetaP * psisp) /
          (Bbatch * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         eta_w eta_pi eta_f Bbatch sig_pi kc rho Delta R_act
         phis psisp isrc fetaP ka HN HM HB Hsig.
  assert (HsN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
  assert (HsM : sqrt (INR M) <> 0).
  { apply Rgt_not_eq; apply sqrt_lt_R0; lra. }
  assert (HBN : Bbatch * sqrt (INR N) <> 0).
  { intro H; apply Rmult_integral in H;
    destruct H as [Hl | Hr]; [exact (HB Hl) | exact (HsN Hr)]. }
  assert (HBM : Bbatch * sqrt (INR M) <> 0).
  { intro H; apply Rmult_integral in H;
    destruct H as [Hl | Hr]; [exact (HB Hl) | exact (HsM Hr)]. }
  assert (Hsig2 : sig_pi ^ 2 <> 0).
  { intro H; apply Hsig; nra. }
  assert (HBM_sig : Bbatch * sqrt (INR M) * sig_pi ^ 2 <> 0).
  { intro H; apply Rmult_integral in H;
    destruct H as [Hl | Hr]; [exact (HBM Hl) | exact (Hsig2 Hr)]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold Step02_cw.
    field; repeat split; try assumption; try reflexivity; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold Step02_cp, force_pi.
    field; repeat split; try assumption; try reflexivity; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
  - unfold Step02_ce.
    field; repeat split; try assumption; try reflexivity; try lra; try nra;
      try (apply Rgt_not_eq; apply sqrt_lt_R0; lra).
Qed.
