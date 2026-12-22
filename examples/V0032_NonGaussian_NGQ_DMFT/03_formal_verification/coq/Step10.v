From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0032_ngq_step10_frechet_covariance_evolution :
  forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r : nat => sumN Q (fun q : nat => wq q * z q r) in
    let dz_bar := fun r : nat => sumN Q (fun q : nat => wq q * dz q r) in
    let Sig_zz := fun r s : nat =>
      sumN Q (fun q : nat => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s : nat =>
      sumN Q (fun q : nat => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s : nat =>
      sumN Q (fun q : nat => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s : nat => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q : nat => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q
       (fun q : nat =>
          wq q *
          ((z q i + dz q i) - (z_bar i + dz_bar i)) *
          ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k).
Proof.
  intros Q wq z dz i k.
  exact (eq47_ngq_frechet_mean_and_symmetric_covariance_evolution Q wq z dz i k).
Qed.
