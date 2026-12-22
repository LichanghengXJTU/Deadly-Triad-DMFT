From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0005_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N B : nat) (gamma sig_pi rho Delta : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (R_act : nat -> R),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)))
    /\
    (sumN B (fun b => force_pi sig_pi rho Delta (R_act b))
       = force_pi sig_pi rho Delta (sumN B R_act)).
Proof.
  intros Y1 Y2 t1 t2 G N B gamma sig_pi rho Delta phi w w_R s s_next R_act HN.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold force_pi, Rdiv.
    rewrite sumN_scale_r.
    rewrite sumN_scale_l.
    reflexivity.
Qed.
