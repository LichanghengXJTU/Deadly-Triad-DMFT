From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_sq (x : R) : R := x * x.

Definition step02_cw (eta_w B : R) (N : nat) : R :=
  eta_w / (B * sqrt (INR N)).

Definition step02_cpi (eta_pi B : R) (M : nat) : R :=
  eta_pi / (B * sqrt (INR M)).

Definition step02_ceta (eta_f B : R) (M : nat) : R :=
  eta_f / (B * sqrt (INR M)).

Definition step02_Fpi (sig_pi rho Delta R_act f_eta psis : R) : R :=
  f_eta * force_pi sig_pi rho Delta R_act * psis.

Definition step02_Feta (isp gamma rho f_eta fetasp : R) : R :=
  isp + gamma * rho * f_eta - fetasp.

Lemma step02_sqrt_batch_scale : forall (B cw : R), 0 < B ->
  step02_sq (sqrt B * cw) = B * step02_sq cw.
Proof.
  intros B cw HB.
  unfold step02_sq.
  assert (HB0 : 0 <= B) by lra.
  assert (Hsq : sqrt B * sqrt B = B).
  { change (Rsqr (sqrt B) = B).
    apply Rsqr_sqrt; exact HB0. }
  replace ((sqrt B * cw) * (sqrt B * cw)) with ((sqrt B * sqrt B) * (cw * cw)) by ring.
  rewrite Hsq.
  reflexivity.
Qed.

Theorem v0087_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\
  (forall (B eta_w eta_pi eta_f sig_pi rho Delta R_act f_eta psis isp fetasp gamma : R)
          (N M : nat),
     0 < B -> 0 < INR N -> 0 < INR M -> 0 < sig_pi ->
     step02_sq (sqrt B * step02_cw eta_w B N) * step02_Fpi sig_pi rho Delta R_act f_eta psis
       + step02_cpi eta_pi B M * step02_Feta isp gamma rho f_eta fetasp * psis
       + step02_ceta eta_f B M * step02_Feta isp gamma rho f_eta fetasp * f_eta =
     B * step02_sq (step02_cw eta_w B N) * step02_Fpi sig_pi rho Delta R_act f_eta psis
       + (eta_pi / (B * sqrt (INR M))) * step02_Feta isp gamma rho f_eta fetasp * psis
       + (eta_f / (B * sqrt (INR M))) * step02_Feta isp gamma rho f_eta fetasp * f_eta).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Y1 Y2 t1 t2 G. unfold dirac_eval. reflexivity.
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros B eta_w eta_pi eta_f sig_pi rho Delta R_act f_eta psis isp fetasp gamma N M HB HN HM Hsig.
    unfold step02_cpi, step02_ceta, step02_Fpi, step02_Feta.
    rewrite (step02_sqrt_batch_scale B (step02_cw eta_w B N) HB).
    reflexivity.
Qed.
