From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_Fw (N : nat) (etaw Bbatch kc rho Delta : R)
    (phi : nat -> Vec) (s : nat) : Vec :=
  fun j => (etaw / (Bbatch * sqrt (INR N))) * kc * rho * Delta * phi s j.

Definition Step02_Fpi (M : nat) (etapi Bbatch ka rho Delta R_act sig_pi2 : R)
    (psi : nat -> Vec) (s : nat) : Vec :=
  fun j => (etapi / (Bbatch * sqrt (INR M))) * ka * rho * Delta * R_act / sig_pi2 * psi s j.

Definition Step02_Feta (M : nat)
    (etaf Bbatch gamma rho kc isrc feta_next : R)
    (psi_next : Vec) : Vec :=
  fun j => (etaf / (Bbatch * sqrt (INR M))) *
           (isrc + gamma * rho * kc - feta_next) * psi_next j.

Definition Step02_Fmu (eta_mu : R) (P : Param4) : Vec :=
  fun j => eta_mu * (p4_pi P j - p4_mu P j).

Lemma Step02_dot_add : forall (N : nat) (u v q : Vec),
  dot N (fun j => u j + v j) q = dot N u q + dot N v q.
Proof.
  intros N u v q.
  unfold dot.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.

Lemma Step02_dot_add4 : forall (N : nat) (a b c d q : Vec),
  dot N (fun j => a j + b j + c j + d j) q =
  dot N a q + dot N b q + dot N c q + dot N d q.
Proof.
  intros N a b c d q.
  rewrite (Step02_dot_add N (fun j => a j + b j + c j) d q).
  rewrite (Step02_dot_add N (fun j => a j + b j) c q).
  rewrite (Step02_dot_add N a b q).
  reflexivity.
Qed.

Theorem v0146_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M : nat) (gamma : R) (phi psi : nat -> Vec) (psi_next : Vec)
    (w w_R : Vec) (s s_next : nat) (P : Param4) (q : Vec)
    (Bbatch etaw etapi etaf eta_mu kc ka isrc rho Delta R_act sigpi2 feta_next : R),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (dot N (fun j =>
       Step02_Fw N etaw Bbatch kc rho Delta phi s j +
       Step02_Fpi M etapi Bbatch ka rho Delta R_act sigpi2 psi s j +
       Step02_Feta M etaf Bbatch gamma rho kc isrc feta_next psi_next j +
       Step02_Fmu eta_mu P j) q =
     dot N (Step02_Fw N etaw Bbatch kc rho Delta phi s) q +
     dot N (Step02_Fpi M etapi Bbatch ka rho Delta R_act sigpi2 psi s) q +
     dot N (Step02_Feta M etaf Bbatch gamma rho kc isrc feta_next psi_next) q +
     dot N (Step02_Fmu eta_mu P) q).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi psi psi_next w w_R s s_next P q
         Bbatch etaw etapi etaf eta_mu kc ka isrc rho Delta R_act sigpi2 feta_next HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - apply Step02_dot_add4.
Qed.
