From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_SectorJ (N : nat) (v probe : Vec) : R :=
  dot N v probe.

Definition step04_Jw (N : nat) (P : Param3) (probe : Vec) : R :=
  step04_SectorJ N (p_w P) probe.

Definition step04_Jpi (N : nat) (P : Param3) (probe : Vec) : R :=
  step04_SectorJ N (p_pi P) probe.

Definition step04_Jmu (N : nat) (P : Param3) (probe : Vec) : R :=
  step04_SectorJ N (p_mu P) probe.

Definition step04_J3_of_nat (x0 x1 x2 : R) (i : nat) : R :=
  match i with
  | O => x0
  | S O => x1
  | _ => x2
  end.

Theorem v0160_step04_gaussian_bilinear_expansion :
  forall (D K_dim N : nat)
         (L_mat : Mat) (q probe : Vec) (P : Param3) (Kmat : Mat),
    Kmat O 1%nat = Kmat 1%nat O ->
    Kmat O 2%nat = Kmat 2%nat O ->
    Kmat 1%nat 2%nat = Kmat 2%nat 1%nat ->
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) *
       quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       sumN 3%nat (fun i =>
         sumN 3%nat (fun j =>
           Kmat i j *
           step04_J3_of_nat
             (step04_Jw N P probe)
             (step04_Jpi N P probe)
             (step04_Jmu N P probe) i *
           step04_J3_of_nat
             (step04_Jw N P probe)
             (step04_Jpi N P probe)
             (step04_Jmu N P probe) j)) =
     - (1 / 2) *
       (Kmat O O * (step04_Jw N P probe) ^ 2
        + Kmat 1%nat 1%nat * (step04_Jpi N P probe) ^ 2
        + Kmat 2%nat 2%nat * (step04_Jmu N P probe) ^ 2
        + 2 * Kmat O 1%nat * (step04_Jw N P probe) * (step04_Jpi N P probe)
        + 2 * Kmat O 2%nat * (step04_Jw N P probe) * (step04_Jmu N P probe)
        + 2 * Kmat 1%nat 2%nat * (step04_Jpi N P probe) * (step04_Jmu N P probe))).
Proof.
  intros D K_dim N L_mat q probe P Kmat H01 H02 H12.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - apply f_equal.
    cbn [sumN step04_J3_of_nat].
    rewrite <- H01, <- H02, <- H12.
    ring.
Qed.
