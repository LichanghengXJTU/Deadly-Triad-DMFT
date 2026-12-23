From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_bilinear (N : nat) (Kmat : Mat) (J : Vec) : R :=
  sumN N (fun i => J i * dot N (fun j => Kmat i j) J).

Definition Step04_cross (N : nat) (Kmat : Mat) (J1 J2 : Vec) : R :=
  sumN N (fun i => J1 i * dot N (fun j => Kmat i j) J2).

Lemma Step04_dot_add_r :
  forall (N : nat) (Krow : nat -> R) (J1 J2 : Vec),
    dot N Krow (fun j => J1 j + J2 j) = dot N Krow J1 + dot N Krow J2.
Proof.
  intros N Krow J1 J2.
  unfold dot.
  transitivity (sumN N (fun j => Krow j * J1 j + Krow j * J2 j)).
  - apply sumN_ext.
    intros j Hj.
    ring.
  - apply sumN_plus.
Qed.

Lemma Step04_sumN4 :
  forall (N : nat) (a b c d : nat -> R),
    sumN N (fun i => a i + b i + c i + d i) =
      sumN N a + sumN N b + sumN N c + sumN N d.
Proof.
  intros N a b c d.
  transitivity (sumN N (fun i => (a i + b i) + (c i + d i))).
  - apply sumN_ext.
    intros i Hi.
    ring.
  - rewrite sumN_plus.
    rewrite (sumN_plus N a b).
    rewrite (sumN_plus N c d).
    ring.
Qed.

Lemma Step04_bilinear_add :
  forall (N : nat) (Kmat : Mat) (J1 J2 : Vec),
    Step04_bilinear N Kmat (fun i => J1 i + J2 i) =
      Step04_bilinear N Kmat J1 +
      Step04_cross N Kmat J1 J2 +
      Step04_cross N Kmat J2 J1 +
      Step04_bilinear N Kmat J2.
Proof.
  intros N Kmat J1 J2.
  unfold Step04_bilinear, Step04_cross.
  assert (Hinner : forall i,
    dot N (fun j => Kmat i j) (fun j => J1 j + J2 j) =
    dot N (fun j => Kmat i j) J1 + dot N (fun j => Kmat i j) J2).
  { intros i.
    apply Step04_dot_add_r.
  }
  transitivity (sumN N (fun i =>
      J1 i * dot N (fun j => Kmat i j) J1
    + J1 i * dot N (fun j => Kmat i j) J2
    + J2 i * dot N (fun j => Kmat i j) J1
    + J2 i * dot N (fun j => Kmat i j) J2)).
  { apply sumN_ext.
    intros i Hi.
    rewrite Hinner.
    ring.
  }
  { rewrite Step04_sumN4.
    reflexivity.
  }
Qed.

Theorem v0199_step04_gaussian_bilinear_expansion :
  forall (D Kdim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (N : nat) (KB : KernelBlocks) (J1 J2 : Vec),
    (- (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) q)
    /\
    (Step04_bilinear N (mat_pp KB) (fun i => J1 i + J2 i) =
      Step04_bilinear N (mat_pp KB) J1 +
      Step04_cross N (mat_pp KB) J1 J2 +
      Step04_cross N (mat_pp KB) J2 J1 +
      Step04_bilinear N (mat_pp KB) J2).
Proof.
  intros D Kdim L_mat q N KB J1 J2.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D Kdim L_mat q).
  - apply Step04_bilinear_add.
Qed.
