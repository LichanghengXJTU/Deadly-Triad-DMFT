From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_dot_scale_l (N : nat) (c : R) (u v : Vec) :
  dot N (fun j => c * u j) v = c * dot N u v.
Proof.
  unfold dot.
  transitivity (sumN N (fun j => c * (u j * v j))).
  - apply sumN_ext. intros j Hj. ring.
  - apply sumN_scale_l.
Qed.

Theorem v0008_step02_dirac_embedding_and_td_decomp :
  (forall (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1))
  /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
          (s s_next : nat),
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next)))
  /\
  (forall (P : Param4) (N : nat)
          (c_w c_pi c_eta kc ka rho Delta sig_pi R_act chi : R)
          (phi_s psi_s psip : Vec),
     dot N (fun j => c_w * (kc * rho * Delta * phi_s j)) (p4_w P)
     + dot N (fun j => c_pi * (ka * force_pi sig_pi rho Delta R_act * psi_s j)) (p4_pi P)
     + (0 * dot N (fun j => (p4_mu P) j) (p4_mu P))
     + dot N (fun j => c_eta * (chi * psip j)) (p4_aux P)
     =
     c_w * dot N (fun j => kc * rho * Delta * phi_s j) (p4_w P)
     + c_pi * dot N (fun j => ka * force_pi sig_pi rho Delta R_act * psi_s j) (p4_pi P)
     + 0
     + c_eta * dot N (fun j => chi * psip j) (p4_aux P)).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros P N c_w c_pi c_eta kc ka rho Delta sig_pi R_act chi phi_s psi_s psip.
    repeat rewrite step02_dot_scale_l.
    ring.
Qed.
