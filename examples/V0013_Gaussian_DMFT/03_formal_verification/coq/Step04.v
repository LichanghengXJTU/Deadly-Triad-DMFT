From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step04_dot_comm :
  forall (D : nat) (u v : Vec),
    dot D u v = dot D v u.
Proof.
  intros D u v.
  unfold dot.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step04_dot_plus_l :
  forall (D : nat) (u v w : Vec),
    dot D (fun j : nat => u j + v j) w = dot D u w + dot D v w.
Proof.
  intros D u v w.
  unfold dot.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step04_dot_plus_r :
  forall (D : nat) (u v w : Vec),
    dot D u (fun j : nat => v j + w j) = dot D u v + dot D u w.
Proof.
  intros D u v w.
  unfold dot.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step04_dot_pair_expansion :
  forall (D : nat) (u v : Vec),
    dot D (fun j : nat => u j + v j) (fun j : nat => u j + v j) =
    dot D u u + 2 * dot D u v + dot D v v.
Proof.
  intros D u v.
  rewrite step04_dot_plus_l.
  rewrite step04_dot_plus_r.
  rewrite step04_dot_plus_r.
  rewrite (step04_dot_comm D v u).
  ring.
Qed.

Lemma step04_dot_pair_cross :
  forall (D : nat) (u v w z : Vec),
    dot D (fun j : nat => u j + v j) (fun j : nat => w j + z j) =
    dot D u w + dot D u z + dot D v w + dot D v z.
Proof.
  intros D u v w z.
  rewrite step04_dot_plus_l.
  rewrite step04_dot_plus_r.
  rewrite step04_dot_plus_r.
  ring.
Qed.

Lemma step04_dot_four_expansion :
  forall (D : nat) (u v w z : Vec),
    dot D
      (fun j : nat => (u j + v j) + (w j + z j))
      (fun j : nat => (u j + v j) + (w j + z j)) =
    dot D u u + dot D v v + dot D w w + dot D z z
    + 2 * dot D u v + 2 * dot D u w + 2 * dot D u z
    + 2 * dot D v w + 2 * dot D v z + 2 * dot D w z.
Proof.
  intros D u v w z.
  rewrite (step04_dot_pair_expansion D
             (fun j : nat => u j + v j)
             (fun j : nat => w j + z j)).
  rewrite (step04_dot_pair_expansion D u v).
  rewrite (step04_dot_pair_expansion D w z).
  rewrite (step04_dot_pair_cross D u v w z).
  ring.
Qed.

Theorem v0013_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (P : Param4),
    sumN K_dim (fun k : nat =>
      (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
    quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    dot D
      (fun j : nat =>
        (p4_w P j + p4_pi P j) + (p4_mu P j + p4_aux P j))
      (fun j : nat =>
        (p4_w P j + p4_pi P j) + (p4_mu P j + p4_aux P j)) =
    dot D (p4_w P) (p4_w P)
    + dot D (p4_pi P) (p4_pi P)
    + dot D (p4_mu P) (p4_mu P)
    + dot D (p4_aux P) (p4_aux P)
    + 2 * dot D (p4_w P) (p4_pi P)
    + 2 * dot D (p4_w P) (p4_mu P)
    + 2 * dot D (p4_w P) (p4_aux P)
    + 2 * dot D (p4_pi P) (p4_mu P)
    + 2 * dot D (p4_pi P) (p4_aux P)
    + 2 * dot D (p4_mu P) (p4_aux P).
Proof.
  intros D K_dim L_mat q P.
  repeat match goal with |- _ /\ _ => split end.
  - assert (H := eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
    lra.
  - exact (step04_dot_four_expansion D
             (p4_w P) (p4_pi P) (p4_mu P) (p4_aux P)).
Qed.
