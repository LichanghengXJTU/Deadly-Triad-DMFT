From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_cw (eta_w : R) (N B : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition Step02_cpi (eta_pi : R) (M B : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition Step02_ceta (eta_f : R) (M B : nat) : R :=
  eta_f / (INR B * sqrt (INR M)).

Theorem v0081_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (p : Param4)
         (phi psi : nat -> Vec)
         (gamma rho kappa Delta R_act eta_w eta_pi eta_f sigma_pi i_sp F_w : R)
         (w_next : Vec) (s s_next : nat)
         (t2 : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sigma_pi <> 0 ->
    (dirac_eval s (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G s (t2 s))
    /\
    (proj_V N phi w_next s + gamma * proj_V N phi (p4_w p) s_next - proj_V N phi (p4_w p) s =
      / sqrt (INR N) * (dot N (fun j => w_next j - p4_w p j) (phi s) +
                        gamma * dot N (p4_w p) (phi s_next)))
    /\
    (1 + dot M (p4_aux p) (psi s) / sqrt (INR M) =
      (sqrt (INR M) + dot M (p4_aux p) (psi s)) / sqrt (INR M))
    /\
    (Step02_cw eta_w N B * (INR B * F_w) =
      (eta_w / sqrt (INR N)) * F_w)
    /\
    (Step02_cpi eta_pi M B * (kappa * force_pi sigma_pi rho Delta R_act) =
      (eta_pi * (kappa * (rho * Delta * R_act))) /
      (INR B * sqrt (INR M) * sigma_pi ^ 2))
    /\
    (Step02_ceta eta_f M B *
      (i_sp + gamma * rho * (1 + dot M (p4_aux p) (psi s) / sqrt (INR M))
       - (1 + dot M (p4_aux p) (psi s_next) / sqrt (INR M))) =
      eta_f *
      (i_sp + gamma * rho * (1 + dot M (p4_aux p) (psi s) / sqrt (INR M))
       - (1 + dot M (p4_aux p) (psi s_next) / sqrt (INR M))) /
      (INR B * sqrt (INR M))).
Proof.
  intros N M B p phi psi gamma rho kappa Delta R_act eta_w eta_pi eta_f sigma_pi i_sp F_w w_next s s_next t2 G HN HM HB Hsigma.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination nat nat s t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w p) w_next s s_next HN).
  - assert (HMs : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    field; repeat split; assumption.
  - unfold Step02_cw.
    assert (HBs : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HNs : sqrt (INR N) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HN).
    assert (HBNnz : INR B * sqrt (INR N) <> 0).
    { intro H. apply Rmult_integral in H; destruct H as [H0 | H0].
      - exact (HBs H0).
      - exact (HNs H0). }
    field; repeat split; assumption.
  - unfold Step02_cpi, force_pi.
    assert (HBs : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HMs : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    assert (Hsigma_sq : sigma_pi * sigma_pi <> 0).
    { intro Hsq. apply Rmult_integral in Hsq; destruct Hsq as [Hs0 | Hs0]; exact (Hsigma Hs0). }
    assert (Hsigma2 : sigma_pi ^ 2 <> 0) by (apply pow_nonzero; exact Hsigma).
    assert (HBMnz : INR B * sqrt (INR M) <> 0).
    { intro H. apply Rmult_integral in H; destruct H as [H0 | H0].
      - exact (HBs H0).
      - exact (HMs H0). }
    assert (Hden : INR B * sqrt (INR M) * sigma_pi ^ 2 <> 0).
    { intro H. apply Rmult_integral in H; destruct H as [H0 | H0].
      - exact (HBMnz H0).
      - exact (Hsigma2 H0). }
    field; repeat split; try assumption.
  - unfold Step02_ceta.
    assert (HBs : INR B <> 0) by (apply Rgt_not_eq; exact HB).
    assert (HMs : sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply sqrt_lt_R0; exact HM).
    assert (HBMnz : INR B * sqrt (INR M) <> 0).
    { intro H. apply Rmult_integral in H; destruct H as [H0 | H0].
      - exact (HBs H0).
      - exact (HMs H0). }
    field; repeat split; assumption.
Qed.
