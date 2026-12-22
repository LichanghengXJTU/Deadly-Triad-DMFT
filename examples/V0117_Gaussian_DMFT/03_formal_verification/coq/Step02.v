From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w Bsz : R) (N : nat) : R :=
  eta_w / (Bsz * sqrt (INR N)).

Definition step02_cpi (eta_pi Bsz : R) (M : nat) : R :=
  eta_pi / (Bsz * sqrt (INR M)).

Definition step02_ceta (eta_f Bsz : R) (M : nat) : R :=
  eta_f / (Bsz * sqrt (INR M)).

Definition step02_Fw (N : nat) (eta_w Bsz : R)
  (kk rr DD : nat -> R) (phis : nat -> Vec) (b j : nat) : R :=
  step02_cw eta_w Bsz N * (kk b * rr b * DD b * phis b j).

Definition step02_Fpi (M : nat) (eta_pi Bsz sig_pi : R)
  (feta rr DD RR : nat -> R) (psis : nat -> Vec) (b j : nat) : R :=
  step02_cpi eta_pi Bsz M *
    (feta b * rr b * DD b * (RR b / (sig_pi ^ 2)) * psis b j).

Definition step02_Feta (M : nat) (eta_f Bsz : R)
  (src : nat -> R) (psis_next : nat -> Vec) (b j : nat) : R :=
  step02_ceta eta_f Bsz M * (src b * psis_next b j).

Theorem v0117_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M nBatch : nat)
         (gamma eta_w eta_pi eta_f Bsz sig_pi : R)
         (phi phis psis psis_next : nat -> Vec)
         (w w_R : Vec)
         (s s_next j : nat)
         (kk rho Delta Ract feta src : nat -> R),
    0 < INR N ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) /\
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun idx => w_R idx - w idx) (phi s) +
           gamma * dot N w (phi s_next)) /\
    sumN nBatch (fun b => step02_Fw N eta_w Bsz kk rho Delta phis b j)
      = eta_w / (Bsz * sqrt (INR N)) *
          sumN nBatch (fun b => kk b * rho b * Delta b * phis b j) /\
    sumN nBatch (fun b =>
      step02_Fpi M eta_pi Bsz sig_pi feta rho Delta Ract psis b j)
      = eta_pi / (Bsz * sqrt (INR M)) *
          sumN nBatch (fun b =>
            feta b * rho b * Delta b * (Ract b / (sig_pi ^ 2)) * psis b j) /\
    sumN nBatch (fun b => step02_Feta M eta_f Bsz src psis_next b j)
      = eta_f / (Bsz * sqrt (INR M)) *
          sumN nBatch (fun b => src b * psis_next b j).
Proof.
  intros Y1 Y2 t1 t2 G N M nBatch gamma eta_w eta_pi eta_f Bsz sig_pi
         phi phis psis psis_next w w_R s s_next j kk rho Delta Ract feta src HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold step02_Fw, step02_cw.
    rewrite sumN_scale_l.
    reflexivity.
  - unfold step02_Fpi, step02_cpi.
    rewrite sumN_scale_l.
    reflexivity.
  - unfold step02_Feta, step02_ceta.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
