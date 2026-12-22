From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0127_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_sN *
      sumN N
        (fun j =>
           Phi i j * (inv_sN * sumN S_cnt (fun b => Phi b j * c b)))
    =
    sumN S_cnt
      (fun b => gram_from_Phi N (inv_sN * inv_sN) Phi i b * c b).
Proof.
  intros N S_cnt inv_sN Phi c i.
  unfold gram_from_Phi.
  assert (Hterm :
    forall j : nat,
      Phi i j * (inv_sN * sumN S_cnt (fun b => Phi b j * c b))
      = sumN S_cnt
          (fun b => Phi i j * (inv_sN * (Phi b j * c b)))).
  {
    intro j.
    rewrite <- (sumN_scale_l S_cnt inv_sN (fun b => Phi b j * c b)).
    rewrite <- (sumN_scale_l S_cnt (Phi i j)
                  (fun b => inv_sN * (Phi b j * c b))).
    reflexivity.
  }
  assert (Hswap_lhs :
    sumN N
      (fun j =>
         Phi i j * (inv_sN * sumN S_cnt (fun b => Phi b j * c b)))
    =
    sumN N
      (fun j =>
         sumN S_cnt
           (fun b => Phi i j * (inv_sN * (Phi b j * c b))))).
  {
    apply sumN_ext.
    intros j Hj.
    apply Hterm.
  }
  rewrite Hswap_lhs.
  rewrite (sumN_comm N S_cnt
             (fun j b => Phi i j * (inv_sN * (Phi b j * c b)))).
  rewrite <- (sumN_scale_l S_cnt inv_sN
                (fun b =>
                   sumN N
                     (fun j => Phi i j * (inv_sN * (Phi b j * c b))))).
  apply sumN_ext.
  intros b Hb.
  assert (Hinner :
    sumN N
      (fun j => Phi i j * (inv_sN * (Phi b j * c b)))
    = (inv_sN * c b) *
      sumN N (fun j => Phi i j * Phi b j)).
  {
    rewrite <- (sumN_scale_l N (inv_sN * c b)
                  (fun j => Phi i j * Phi b j)).
    apply sumN_ext.
    intros j Hj.
    ring.
  }
  rewrite Hinner.
  ring.
Qed.
