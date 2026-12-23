From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Qaa (B : nat) (K : nat -> nat -> R) (a k : nat -> R) : R :=
  sumN B (fun i => sumN B (fun j => (a i * k i) * K i j * (a j * k j))).

Definition Step05_Qac (B : nat) (K : nat -> nat -> R)
    (a ka c kc : nat -> R) : R :=
  sumN B (fun i => sumN B (fun j => (a i * ka i) * K i j * (c j * kc j))).

Definition Step05_Qtot (B : nat) (K : nat -> nat -> R)
    (a ka c kc : nat -> R) : R :=
  Step05_Qaa B K a ka + 2 * Step05_Qac B K a ka c kc + Step05_Qaa B K c kc.

Lemma Step05_sum2_add_l :
  forall (B : nat) (K : nat -> nat -> R) (u v w : nat -> R),
    sumN B (fun i => sumN B (fun j => (u i + v i) * K i j * w j))
    = sumN B (fun i => sumN B (fun j => u i * K i j * w j))
      + sumN B (fun i => sumN B (fun j => v i * K i j * w j)).
Proof.
  intros B K u v w.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma Step05_sum2_add_r :
  forall (B : nat) (K : nat -> nat -> R) (u v w : nat -> R),
    sumN B (fun i => sumN B (fun j => u i * K i j * (v j + w j)))
    = sumN B (fun i => sumN B (fun j => u i * K i j * v j))
      + sumN B (fun i => sumN B (fun j => u i * K i j * w j)).
Proof.
  intros B K u v w.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros i Hi.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma Step05_sum2_swap :
  forall (B : nat) (K : nat -> nat -> R) (A C : nat -> R),
    (forall i j, (i < B)%nat -> (j < B)%nat -> K i j = K j i) ->
    sumN B (fun i => sumN B (fun j => A i * K i j * C j))
    = sumN B (fun i => sumN B (fun j => C i * K i j * A j)).
Proof.
  intros B K A C Hsym.
  rewrite sumN_comm.
  apply sumN_ext.
  intros i Hi.
  apply sumN_ext.
  intros j Hj.
  assert (HK : K j i = K i j) by (exact (Hsym j i Hj Hi)).
  rewrite HK.
  ring.
Qed.

Lemma Step05_mix_expansion :
  forall (B : nat) (K : nat -> nat -> R) (A C : nat -> R),
    sumN B (fun i => sumN B (fun j => (A i + C i) * K i j * (A j + C j)))
    = sumN B (fun i => sumN B (fun j => A i * K i j * A j))
      + sumN B (fun i => sumN B (fun j => A i * K i j * C j))
      + sumN B (fun i => sumN B (fun j => C i * K i j * A j))
      + sumN B (fun i => sumN B (fun j => C i * K i j * C j)).
Proof.
  intros B K A C.
  rewrite Step05_sum2_add_l.
  rewrite Step05_sum2_add_r.
  rewrite Step05_sum2_add_r.
  ring.
Qed.

Lemma Step05_Qaa_scale :
  forall (B : nat) (K : nat -> nat -> R) (a k : nat -> R) (eta : R),
    Step05_Qaa B K (fun b => eta * a b) k
    = eta * eta * Step05_Qaa B K a k.
Proof.
  intros B K a k eta.
  unfold Step05_Qaa.
  transitivity
    (sumN B (fun i => eta * eta *
      sumN B (fun j => (a i * k i) * K i j * (a j * k j)))).
  - apply sumN_ext.
    intros i Hi.
    transitivity
      (sumN B (fun j => eta * eta *
        ((a i * k i) * K i j * (a j * k j)))).
    + apply sumN_ext.
      intros j Hj.
      ring.
    + rewrite sumN_scale_l.
      reflexivity.
  - rewrite sumN_scale_l.
    reflexivity.
Qed.

Lemma Step05_Qac_scale :
  forall (B : nat) (K : nat -> nat -> R)
         (a ka c kc : nat -> R) (eta theta : R),
    Step05_Qac B K (fun b => eta * a b) ka (fun b => theta * c b) kc
    = eta * theta * Step05_Qac B K a ka c kc.
Proof.
  intros B K a ka c kc eta theta.
  unfold Step05_Qac.
  transitivity
    (sumN B (fun i => eta * theta *
      sumN B (fun j => (a i * ka i) * K i j * (c j * kc j)))).
  - apply sumN_ext.
    intros i Hi.
    transitivity
      (sumN B (fun j => eta * theta *
        ((a i * ka i) * K i j * (c j * kc j)))).
    + apply sumN_ext.
      intros j Hj.
      ring.
    + rewrite sumN_scale_l.
      reflexivity.
  - rewrite sumN_scale_l.
    reflexivity.
Qed.

Theorem v0165_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> nat -> R)
         (aw ap kc ka : nat -> R),
    (forall i j, (i < B)%nat -> (j < B)%nat -> K i j = K j i) ->
    (Step05_Qtot B K aw kc ap ka =
       sumN B (fun i => sumN B (fun j =>
         (aw i * kc i + ap i * ka i) * K i j *
         (aw j * kc j + ap j * ka j))))
    /\
    (Step05_Qac B K aw kc ap ka =
       Step05_Qac B K ap ka aw kc)
    /\
    (forall (eta_w eta_pi : R) (z_w z_pi : nat -> R),
       Step05_Qtot B K (fun b => eta_w * z_w b) kc
                         (fun b => eta_pi * z_pi b) ka =
       eta_w * eta_w * Step05_Qaa B K z_w kc
       + 2 * (eta_w * eta_pi) * Step05_Qac B K z_w kc z_pi ka
       + eta_pi * eta_pi * Step05_Qaa B K z_pi ka).
Proof.
  intros B K aw ap kc ka Hsym.
  repeat match goal with |- _ /\ _ => split end.
  - unfold Step05_Qtot, Step05_Qaa, Step05_Qac.
    rewrite (Step05_mix_expansion B K
      (fun i => aw i * kc i) (fun i => ap i * ka i)).
    assert (Hswap :
      sumN B (fun i => sumN B (fun j =>
        (ap i * ka i) * K i j * (aw j * kc j)))
      = sumN B (fun i => sumN B (fun j =>
        (aw i * kc i) * K i j * (ap j * ka j)))).
    { apply (Step05_sum2_swap B K
        (fun i => ap i * ka i) (fun i => aw i * kc i)).
      intros i j Hi Hj.
      exact (Hsym i j Hi Hj). }
    rewrite Hswap.
    ring.
  - unfold Step05_Qac.
    apply (Step05_sum2_swap B K
      (fun i => aw i * kc i) (fun i => ap i * ka i)).
    exact Hsym.
  - intros eta_w eta_pi z_w z_pi.
    unfold Step05_Qtot.
    rewrite Step05_Qaa_scale.
    rewrite Step05_Qac_scale.
    rewrite Step05_Qaa_scale.
    ring.
Qed.
