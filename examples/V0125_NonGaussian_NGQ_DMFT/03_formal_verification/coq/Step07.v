From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_v0125_kernel_projection :
  forall (N B : nat) (inv_sN sc : R) (Phi : Mat) (w c : Vec),
    (forall j, (j < N)%nat ->
       sumN B (fun b => Phi b j * c b) = sc * w j) ->
    inv_sN * inv_sN * sc = inv_sN ->
    forall b, (b < B)%nat ->
      sumN B (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c b')
      = inv_sN * sumN N (fun j => Phi b j * w j).
Proof.
  intros N B inv_sN sc Phi w c Hc Hscale b Hb.
  unfold gram_from_Phi; try unfold dot.
  transitivity
    (sumN B
       (fun b' =>
          (inv_sN * inv_sN *
             sumN N (fun j => Phi b j * Phi b' j)) * c b')).
  { apply sumN_ext. intros b' Hb'. ring. }
  assert (Hfactor :
    sumN B
      (fun b' =>
         (inv_sN * inv_sN *
            sumN N (fun j => Phi b j * Phi b' j)) * c b')
    = (inv_sN * inv_sN) *
      sumN B
        (fun b' =>
           sumN N (fun j => Phi b j * Phi b' j) * c b')).
  { rewrite <- sumN_scale_l.
    apply sumN_ext. intros b' Hb'. ring. }
  rewrite Hfactor.
  assert (Hinner :
    sumN B
      (fun b' =>
         sumN N (fun j => Phi b j * Phi b' j) * c b')
    = sumN B
      (fun b' =>
         sumN N
           (fun j => (Phi b j * Phi b' j) * c b'))).
  { apply sumN_ext. intros b' Hb'.
    symmetry. apply sumN_scale_r. }
  rewrite Hinner.
  rewrite sumN_comm.
  assert (Hinner2 :
    sumN N
      (fun j =>
         sumN B
           (fun b' => (Phi b j * Phi b' j) * c b'))
    = sumN N
      (fun j =>
         Phi b j *
         sumN B (fun b' => Phi b' j * c b'))).
  { apply sumN_ext. intros j Hj.
    transitivity
      (sumN B (fun b' => Phi b j * (Phi b' j * c b'))).
    - apply sumN_ext. intros b' Hb'. ring.
    - rewrite sumN_scale_l. reflexivity. }
  rewrite Hinner2.
  assert (Hinner3 :
    sumN N
      (fun j =>
         Phi b j *
         sumN B (fun b' => Phi b' j * c b'))
    = sumN N (fun j => Phi b j * (sc * w j))).
  { apply sumN_ext. intros j Hj.
    rewrite (Hc j Hj). reflexivity. }
  rewrite Hinner3.
  assert (Hinner4 :
    sumN N (fun j => Phi b j * (sc * w j))
    = sc * sumN N (fun j => Phi b j * w j)).
  { transitivity
      (sumN N (fun j => sc * (Phi b j * w j))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hinner4.
  rewrite <- Rmult_assoc.
  rewrite Hscale.
  reflexivity.
Qed.

Theorem v0125_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN sc_w sc_pi : R)
    (Phi Psi : Mat) (w th_pi c_w c_pi : Vec),
    (forall j, (j < N)%nat ->
       sumN B (fun b => Phi b j * c_w b) = sc_w * w j) ->
    (forall j, (j < N)%nat ->
       sumN B (fun b => Psi b j * c_pi b) = sc_pi * th_pi j) ->
    inv_sN * inv_sN * sc_w = inv_sN ->
    inv_sN * inv_sN * sc_pi = inv_sN ->
    (forall b, (b < B)%nat ->
       sumN B
         (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c_w b')
       = inv_sN * sumN N (fun j => Phi b j * w j))
    /\
    (forall b, (b < B)%nat ->
       sumN B
         (fun b' => gram_from_Phi N (inv_sN * inv_sN) Psi b b' * c_pi b')
       = inv_sN * sumN N (fun j => Psi b j * th_pi j)).
Proof.
  intros N B inv_sN sc_w sc_pi Phi Psi w th_pi c_w c_pi
         Hcw Hcpi Hsw Hspi.
  repeat match goal with |- _ /\ _ => split end.
  - intros b Hb.
    exact (step07_v0125_kernel_projection
             N B inv_sN sc_w Phi w c_w Hcw Hsw b Hb).
  - intros b Hb.
    exact (step07_v0125_kernel_projection
             N B inv_sN sc_pi Psi th_pi c_pi Hcpi Hspi b Hb).
Qed.
