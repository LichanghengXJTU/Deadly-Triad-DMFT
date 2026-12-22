From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0034_ngq_step07_kernel_span_projection :
  forall (N M : nat) (Phi : Mat) (Vw : Vec) (c : Vec),
    (forall a b : nat,
       gram_from_Phi N 1 Phi a b =
       sumN N (fun i => Phi a i * Phi b i)) ->
    (forall b : nat,
       sumN M (fun a => gram_from_Phi N 1 Phi b a * c a) =
       sumN N (fun n => Phi b n * Vw n)) ->
    (forall a b : nat,
       gram_from_Phi N 1 Phi a b =
       gram_from_Phi N 1 Phi b a)
    /\ sumN M (fun a => c a * sumN N (fun n => Phi a n * Vw n))
       = sumN N (fun n => Vw n * sumN M (fun a => Phi a n * c a))
    /\ (forall b : nat,
          sumN N (fun n => Phi b n *
                 (Vw n - sumN M (fun a => Phi a n * c a))) = 0).
Proof.
  intros N M Phi Vw c Hgram Hnor.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - intros a b.
    rewrite (Hgram a b), (Hgram b a).
    apply sumN_ext.
    intros i Hi.
    ring.
  - transitivity
        (sumN M (fun a => sumN N (fun n => c a * (Phi a n * Vw n)))).
    + apply sumN_ext.
      intros a Ha.
      symmetry.
      apply sumN_scale_l.
    + transitivity
          (sumN N (fun n => sumN M (fun a => c a * (Phi a n * Vw n)))).
      * apply sumN_comm.
      * apply sumN_ext.
        intros n Hn.
        rewrite <- (sumN_scale_l M (Vw n) (fun a => Phi a n * c a)).
        apply sumN_ext.
        intros a Ha.
        ring.
  - intros b.
    assert (Hsplit :
      sumN N (fun n => Phi b n *
        (Vw n - sumN M (fun a => Phi a n * c a)))
      = sumN N (fun n => Phi b n * Vw n)
        - sumN N (fun n =>
            Phi b n * sumN M (fun a => Phi a n * c a))).
    { rewrite <- (sumN_minus N
        (fun n => Phi b n * Vw n)
        (fun n => Phi b n * sumN M (fun a => Phi a n * c a))).
      apply sumN_ext.
      intros n Hn.
      ring.
    }
    rewrite Hsplit.
    assert (Hproj :
      sumN N (fun n =>
        Phi b n * sumN M (fun a => Phi a n * c a))
      = sumN M (fun a => gram_from_Phi N 1 Phi b a * c a)).
    { transitivity
          (sumN N (fun n =>
             sumN M (fun a => Phi b n * (Phi a n * c a)))).
      - apply sumN_ext.
        intros n Hn.
        symmetry.
        apply sumN_scale_l.
      - transitivity
            (sumN M (fun a =>
               sumN N (fun n => Phi b n * (Phi a n * c a)))).
        + apply sumN_comm.
        + apply sumN_ext.
          intros a Ha.
          transitivity
            (sumN N (fun n => (Phi b n * Phi a n) * c a)).
          * apply sumN_ext.
            intros n Hn.
            ring.
          * transitivity
                (sumN N (fun n => Phi b n * Phi a n) * c a).
            -- apply sumN_scale_r.
            -- rewrite (Hgram b a).
               reflexivity.
    }
    rewrite Hproj.
    rewrite (Hnor b).
    lra.
Qed.
