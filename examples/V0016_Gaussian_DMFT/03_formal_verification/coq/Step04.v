From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Lemma v0016_step04_bilin_row :
  forall (N : nat) (k : nat -> nat -> R) (u : nat -> R),
    sumN N (fun i => u i * sumN N (fun j => k i j * u j)) =
    sumN N (fun i => sumN N (fun j => k i j * u i * u j)).
Proof.
  intros N k u.
  apply sumN_ext.
  intros i Hi.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Theorem v0016_step04_gaussian_bilinear_expansion :
  (forall (kvar jcurr g : R), 0 < kvar ->
     exp (- (g * g) / (2 * kvar) - jcurr * g) =
     exp ((1 / 2) * kvar * jcurr ^ 2) *
       exp (- (((g + kvar * jcurr) * (g + kvar * jcurr)) / (2 * kvar)))) /\
  (forall (N : nat) (k : nat -> nat -> R) (u v : nat -> R),
     - (1 / 2) *
       (sumN N (fun i => u i * sumN N (fun j => k i j * u j)) +
        sumN N (fun i => v i * sumN N (fun j => k i j * v j))) =
     - (1 / 2) *
       (sumN N (fun i => sumN N (fun j => k i j * u i * u j)) +
        sumN N (fun i => sumN N (fun j => k i j * v i * v j)))) /\
  (forall (j1 j2 j3 j4 : R)
          (k11 k12 k13 k14
           k21 k22 k23 k24
           k31 k32 k33 k34
           k41 k42 k43 k44 : R),
     - (1 / 2) *
       (j1 * (k11 * j1 + k12 * j2 + k13 * j3 + k14 * j4) +
        j2 * (k21 * j1 + k22 * j2 + k23 * j3 + k24 * j4) +
        j3 * (k31 * j1 + k32 * j2 + k33 * j3 + k34 * j4) +
        j4 * (k41 * j1 + k42 * j2 + k43 * j3 + k44 * j4)) =
     - (1 / 2) *
       (k11 * j1 * j1 + k12 * j1 * j2 + k13 * j1 * j3 + k14 * j1 * j4 +
        k21 * j2 * j1 + k22 * j2 * j2 + k23 * j2 * j3 + k24 * j2 * j4 +
        k31 * j3 * j1 + k32 * j3 * j2 + k33 * j3 * j3 + k34 * j3 * j4 +
        k41 * j4 * j1 + k42 * j4 * j2 + k43 * j4 * j3 + k44 * j4 * j4)).
Proof.
  split.
  - intros kvar jcurr g hk.
    replace (- (g * g) / (2 * kvar) - jcurr * g)
      with ((1 / 2) * kvar * jcurr ^ 2 +
            (- (((g + kvar * jcurr) * (g + kvar * jcurr)) / (2 * kvar))))
      by (field; repeat split; lra).
    rewrite <- exp_plus.
    reflexivity.
  - split.
    + intros N k u v.
      rewrite (v0016_step04_bilin_row N k u).
      rewrite (v0016_step04_bilin_row N k v).
      reflexivity.
    + intros j1 j2 j3 j4 k11 k12 k13 k14
             k21 k22 k23 k24
             k31 k32 k33 k34
             k41 k42 k43 k44.
      ring.
Qed.
