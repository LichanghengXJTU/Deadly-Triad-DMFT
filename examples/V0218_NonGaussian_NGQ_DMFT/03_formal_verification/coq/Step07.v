From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_gram_proj_entry :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN N
      (fun k : nat =>
         (inv_sN * Phi i k) *
         sumN Sdim (fun j : nat => (inv_sN * Phi j k) * c j))
    =
    sumN Sdim
      (fun j : nat =>
         gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j).
Proof.
  intros N Sdim inv_sN Phi c i.
  transitivity
    (sumN N (fun k : nat =>
       sumN Sdim (fun j : nat =>
         (inv_sN * Phi i k) *
         ((inv_sN * Phi j k) * c j)))).
  { apply sumN_ext. intros k Hk.
    symmetry. apply sumN_scale_l. }
  transitivity
    (sumN Sdim (fun j : nat =>
       sumN N (fun k : nat =>
         (inv_sN * Phi i k) *
         ((inv_sN * Phi j k) * c j)))).
  { apply sumN_comm. }
  apply sumN_ext. intros j Hj.
  transitivity
    (sumN N (fun k : nat =>
       ((inv_sN * inv_sN) * (Phi i k * Phi j k)) * c j)).
  { apply sumN_ext. intros k Hk. ring. }
  rewrite sumN_scale_r, sumN_scale_l.
  unfold gram_from_Phi.
  ring.
Qed.

Theorem v0218_ngq_step07_kernel_span_projection :
  forall (N M Sdim : nat) (inv_sN inv_sM : R)
         (Phi Psi : Mat) (c_w c_pi c_mu : Vec),
    (forall i : nat,
       sumN N
         (fun k : nat =>
            (inv_sN * Phi i k) *
            sumN Sdim (fun j : nat => (inv_sN * Phi j k) * c_w j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi N (inv_sN * inv_sN) Phi i j * c_w j))
    /\
    (forall i : nat,
       sumN M
         (fun k : nat =>
            (inv_sM * Psi i k) *
            sumN Sdim (fun j : nat => (inv_sM * Psi j k) * c_pi j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi M (inv_sM * inv_sM) Psi i j * c_pi j))
    /\
    (forall i : nat,
       sumN M
         (fun k : nat =>
            (inv_sM * Psi i k) *
            sumN Sdim (fun j : nat => (inv_sM * Psi j k) * c_mu j))
       =
       sumN Sdim
         (fun j : nat =>
            gram_from_Phi M (inv_sM * inv_sM) Psi i j * c_mu j)).
Proof.
  intros N M Sdim inv_sN inv_sM Phi Psi c_w c_pi c_mu.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - intro i.
    exact (Step07_gram_proj_entry N Sdim inv_sN Phi c_w i).
  - intro i.
    exact (Step07_gram_proj_entry M Sdim inv_sM Psi c_pi i).
  - intro i.
    exact (Step07_gram_proj_entry M Sdim inv_sM Psi c_mu i).
Qed.
