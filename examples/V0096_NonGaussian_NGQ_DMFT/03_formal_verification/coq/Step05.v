From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_batch_form (B : nat) (K : Mat) (v : Vec) : R :=
  sumN B (fun b => sumN B (fun d => K b d * v b * v d)).

Definition step05_batch_cross (B : nat) (K : Mat) (u v : Vec) : R :=
  sumN B (fun b => sumN B (fun d => K b d * u b * v d)).

Lemma step05_batch_form_add :
  forall (B : nat) (K : Mat) (u v : Vec),
    step05_batch_form B K (fun b => u b + v b) =
      step05_batch_form B K u + step05_batch_form B K v +
      step05_batch_cross B K u v + step05_batch_cross B K v u.
Proof.
  intros B K u v.
  unfold step05_batch_form, step05_batch_cross.
  rewrite <- (sumN_plus B
    (fun b => sumN B (fun d => K b d * u b * u d))
    (fun b => sumN B (fun d => K b d * v b * v d))).
  rewrite <- (sumN_plus B
    (fun b => sumN B (fun d => K b d * u b * u d) +
              sumN B (fun d => K b d * v b * v d))
    (fun b => sumN B (fun d => K b d * u b * v d))).
  rewrite <- (sumN_plus B
    (fun b => sumN B (fun d => K b d * u b * u d) +
              sumN B (fun d => K b d * v b * v d) +
              sumN B (fun d => K b d * u b * v d))
    (fun b => sumN B (fun d => K b d * v b * u d))).
  apply sumN_ext; intros b Hb.
  rewrite <- (sumN_plus B
    (fun d => K b d * u b * u d)
    (fun d => K b d * v b * v d)).
  rewrite <- (sumN_plus B
    (fun d => K b d * u b * u d + K b d * v b * v d)
    (fun d => K b d * u b * v d)).
  rewrite <- (sumN_plus B
    (fun d => K b d * u b * u d + K b d * v b * v d + K b d * u b * v d)
    (fun d => K b d * v b * u d)).
  apply sumN_ext; intros d Hd.
  nra.
Qed.

Lemma step05_batch_cross_sym :
  forall (B : nat) (K : Mat) (u v : Vec),
    (forall b d, (b < B)%nat -> (d < B)%nat -> K b d = K d b) ->
    step05_batch_cross B K u v = step05_batch_cross B K v u.
Proof.
  intros B K u v Hsym.
  unfold step05_batch_cross.
  rewrite sumN_comm.
  apply sumN_ext; intros b Hb.
  apply sumN_ext; intros d Hd.
  rewrite (Hsym d b Hd Hb).
  nra.
Qed.

Theorem v0096_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : Mat) (kc ka xi_w xi_pi : Vec),
    (forall b d, (b < B)%nat -> (d < B)%nat -> K b d = K d b) ->
    step05_batch_form B K (fun b => kc b * xi_w b + ka b * xi_pi b)
      = step05_batch_form B K (fun b => kc b * xi_w b)
        + step05_batch_form B K (fun b => ka b * xi_pi b)
        + step05_batch_cross B K (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b)
        + step05_batch_cross B K (fun b => ka b * xi_pi b) (fun b => kc b * xi_w b)
    /\ step05_batch_cross B K (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b)
       = step05_batch_cross B K (fun b => ka b * xi_pi b) (fun b => kc b * xi_w b)
    /\ step05_batch_form B K (fun b => kc b * xi_w b + ka b * xi_pi b)
       = step05_batch_form B K (fun b => kc b * xi_w b)
         + step05_batch_form B K (fun b => ka b * xi_pi b)
         + 2 * step05_batch_cross B K (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b)
    /\ step05_batch_form B K (fun b => kc b * xi_w b)
       = sumN B (fun b => sumN B (fun d =>
            K b d * (kc b * kc d) * (xi_w b * xi_w d)))
    /\ step05_batch_form B K (fun b => ka b * xi_pi b)
       = sumN B (fun b => sumN B (fun d =>
            K b d * (ka b * ka d) * (xi_pi b * xi_pi d)))
    /\ step05_batch_cross B K (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b)
       = sumN B (fun b => sumN B (fun d =>
            K b d * (kc b * ka d) * (xi_w b * xi_pi d)))
    /\ step05_batch_form B K (fun b => kc b * xi_w b + ka b * xi_pi b)
       = sumN B (fun b => sumN B (fun d =>
            K b d * ((kc b * kc d) * (xi_w b * xi_w d)
                   + (kc b * ka d) * (xi_w b * xi_pi d)
                   + (ka b * kc d) * (xi_pi b * xi_w d)
                   + (ka b * ka d) * (xi_pi b * xi_pi d)))).
Proof.
  intros B K kc ka xi_w xi_pi Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - apply step05_batch_form_add.
  - apply step05_batch_cross_sym; exact Hsym.
  - pose proof (step05_batch_form_add B K
        (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b)) as Hadd.
    pose proof (step05_batch_cross_sym B K
        (fun b => kc b * xi_w b) (fun b => ka b * xi_pi b) Hsym) as Hcr.
    rewrite Hadd, Hcr.
    lra.
  - unfold step05_batch_form.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    nra.
  - unfold step05_batch_form.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    nra.
  - unfold step05_batch_cross.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    nra.
  - unfold step05_batch_form.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros d Hd.
    nra.
Qed.
