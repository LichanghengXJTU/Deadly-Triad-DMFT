From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0137_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (KB : KernelBlocks) (J1 J2 : Vec),
    (- (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (sumN D (fun i : nat => J1 i * sumN D (fun j : nat => (mat_pp KB i j + mat_p'p' KB i j + mat_ss KB i j) * J2 j)) =
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_pp KB i j * J2 j)) +
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_p'p' KB i j * J2 j)) +
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_ss KB i j * J2 j))).
Proof.
  intros D K_dim L_mat q KB J1 J2.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner : forall i : nat,
      sumN D (fun j : nat => (mat_pp KB i j + mat_p'p' KB i j + mat_ss KB i j) * J2 j) =
      sumN D (fun j : nat => mat_pp KB i j * J2 j) +
      sumN D (fun j : nat => mat_p'p' KB i j * J2 j) +
      sumN D (fun j : nat => mat_ss KB i j * J2 j)).
    { intros i.
      assert (H1 : sumN D (fun j : nat => (mat_pp KB i j + mat_p'p' KB i j + mat_ss KB i j) * J2 j) =
                   sumN D (fun j : nat => mat_pp KB i j * J2 j + (mat_p'p' KB i j * J2 j + mat_ss KB i j * J2 j))).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite H1. rewrite sumN_plus. rewrite sumN_plus. ring. }
    assert (Houter :
      sumN D (fun i : nat => J1 i * sumN D (fun j : nat => (mat_pp KB i j + mat_p'p' KB i j + mat_ss KB i j) * J2 j)) =
      sumN D (fun i : nat => J1 i * (sumN D (fun j : nat => mat_pp KB i j * J2 j) + sumN D (fun j : nat => mat_p'p' KB i j * J2 j) + sumN D (fun j : nat => mat_ss KB i j * J2 j)))).
    { apply sumN_ext. intros i Hi. rewrite Hinner. reflexivity. }
    rewrite Houter.
    assert (H2 :
      sumN D (fun i : nat => J1 i * (sumN D (fun j : nat => mat_pp KB i j * J2 j) + sumN D (fun j : nat => mat_p'p' KB i j * J2 j) + sumN D (fun j : nat => mat_ss KB i j * J2 j))) =
      sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_pp KB i j * J2 j) + (J1 i * sumN D (fun j : nat => mat_p'p' KB i j * J2 j) + J1 i * sumN D (fun j : nat => mat_ss KB i j * J2 j)))).
    { apply sumN_ext. intros i Hi. ring. }
    rewrite H2. rewrite sumN_plus. rewrite sumN_plus. ring.
Qed.
