From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record DVec2 : Type := dvec2 { dv1 : R; dv2 : R }.
Record DMat2 : Type := dmk2 { d11 : R; d12 : R; d21 : R; d22 : R }.

Definition dadd2 (X Y : DMat2) : DMat2 :=
  dmk2 (d11 X + d11 Y) (d12 X + d12 Y) (d21 X + d21 Y) (d22 X + d22 Y).

Definition dsub2 (X Y : DMat2) : DMat2 :=
  dmk2 (d11 X - d11 Y) (d12 X - d12 Y) (d21 X - d21 Y) (d22 X - d22 Y).

Definition dscale2 (c : R) (X : DMat2) : DMat2 :=
  dmk2 (c * d11 X) (c * d12 X) (c * d21 X) (c * d22 X).

Definition dmul2 (X Y : DMat2) : DMat2 :=
  dmk2
    (d11 X * d11 Y + d12 X * d21 Y)
    (d11 X * d12 Y + d12 X * d22 Y)
    (d21 X * d11 Y + d22 X * d21 Y)
    (d21 X * d12 Y + d22 X * d22 Y).

Definition dtrans2 (X : DMat2) : DMat2 :=
  dmk2 (d11 X) (d21 X) (d12 X) (d22 X).

Definition douter2 (u v : DVec2) : DMat2 :=
  dmk2 (dv1 u * dv1 v) (dv1 u * dv2 v) (dv2 u * dv1 v) (dv2 u * dv2 v).

Definition done2 : DMat2 := dmk2 1 0 0 1.

Definition dPnext1 (B : R) (P A Q : DMat2) (u : DVec2) : DMat2 :=
  let R1 := dmul2 P (dtrans2 A) in
  let R2 := dmul2 A P in
  let R3 := dscale2 (1 / B) (dsub2 Q (douter2 u u)) in
  let R4 := dscale2 ((B - 1) / B) (dmul2 (dmul2 A P) (dtrans2 A)) in
  dadd2 P (dadd2 R1 (dadd2 R2 (dadd2 R3 R4))).

Definition dPnext2 (B : R) (P A Q : DMat2) (u : DVec2) : DMat2 :=
  let C := dadd2 done2 A in
  let R1 := dmul2 (dmul2 C P) (dtrans2 C) in
  let R2 := dsub2 (dsub2 Q (douter2 u u)) (dmul2 (dmul2 A P) (dtrans2 A)) in
  dadd2 R1 (dscale2 (1 / B) R2).

Definition dtrace2 (X : DMat2) : R := d11 X + d22 X.
Definition dfrob2 (X Y : DMat2) : R := dtrace2 (dmul2 X (dtrans2 Y)).

Record DState3 : Type := dst3 { ds1 : R; ds2 : R; ds3 : R }.
Record DNoise3 : Type := dns3 { dn1 : R; dn2 : R; dn3 : R }.

Definition dmacro_step (x : DState3) (y : DNoise3) : DState3 :=
  dst3 (ds1 x + dn1 y) (ds2 x + dn2 y) (ds3 x + dn3 y).

Definition dmacro_noise_to_state (y : DNoise3) : DState3 :=
  dst3 (dn1 y) (dn2 y) 0.

Definition dmacro_add (x z : DState3) : DState3 :=
  dst3 (ds1 x + ds1 z) (ds2 x + ds2 z) (ds3 x + ds3 z).

Lemma dmat2_ext : forall X Y : DMat2,
  d11 X = d11 Y -> d12 X = d12 Y -> d21 X = d21 Y -> d22 X = d22 Y -> X = Y.
Proof.
  intros X Y H11 H12 H21 H22.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in *.
  subst.
  reflexivity.
Qed.

Lemma v0003_pnext_batch_equiv :
  forall (B : R) (P A Q : DMat2) (u : DVec2),
    B <> 0 -> dPnext1 B P A Q u = dPnext2 B P A Q u.
Proof.
  intros B P A Q u HB.
  apply dmat2_ext;
  unfold dPnext1, dPnext2, dadd2, dsub2, dscale2, dmul2, dtrans2, douter2, done2;
  simpl; field; lra.
Qed.

Lemma v0003_pnext_sym :
  forall (B : R) (P A Q : DMat2) (u : DVec2),
    B <> 0 ->
    d12 P = d21 P ->
    d12 Q = d21 Q ->
    d12 (dPnext2 B P A Q u) = d21 (dPnext2 B P A Q u).
Proof.
  intros B P A Q u HB HP HQ.
  unfold dPnext2, dadd2, dsub2, dscale2, dmul2, dtrans2, douter2, done2.
  simpl.
  replace (d21 P) with (d12 P) by lra.
  replace (d21 Q) with (d12 Q) by lra.
  field; lra.
Qed.

Lemma v0003_pnext_at_one :
  forall (P A Q : DMat2) (u : DVec2),
    dPnext2 1 P A Q u =
    dadd2 P
      (dadd2 (dmul2 P (dtrans2 A))
        (dadd2 (dmul2 A P) (dsub2 Q (douter2 u u)))).
Proof.
  intros P A Q u.
  apply dmat2_ext;
  unfold dPnext2, dadd2, dsub2, dscale2, dmul2, dtrans2, douter2, done2;
  simpl; field; lra.
Qed.

Lemma v0003_total_covariance :
  forall p0 p1 m0 m1 W0 W1 : R,
    p0 + p1 = 1 ->
    p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
    p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
    =
    p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
    (p0 * m0 + p1 * m1) ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hsum.
  replace p1 with (1 - p0) by lra.
  ring.
Qed.

Lemma v0003_gram_isometry :
  forall Phi V Psi : DMat2,
    dfrob2 (dmul2 (dtrans2 Phi) (dmul2 V Psi))
           (dmul2 (dtrans2 Phi) (dmul2 V Psi))
    =
    dtrace2
      (dmul2
        (dmul2
          (dmul2
            (dmul2 (dmul2 Phi (dtrans2 Phi)) V)
            Psi)
          (dtrans2 Psi))
        (dtrans2 V)).
Proof.
  intros Phi V Psi.
  unfold dfrob2, dtrace2, dmul2, dtrans2.
  simpl.
  ring.
Qed.

Lemma v0003_macro_step_noise_zero :
  forall (x : DState3) (y : DNoise3),
    dn3 y = 0 ->
    dmacro_step x y = dmacro_add x (dmacro_noise_to_state y).
Proof.
  intros x y Hy.
  destruct x as [x1 x2 x3].
  destruct y as [y1 y2 y3].
  simpl in *.
  subst y3.
  reflexivity.
Qed.

Theorem v0003_step10_closed_macro_evolution_and_symmetry :
  forall (B : R) (P A Q : DMat2) (u : DVec2)
         (Phi V Psi : DMat2)
         (p0 p1 m0 m1 W0 W1 : R)
         (x : DState3) (y : DNoise3),
    B <> 0 ->
    d12 P = d21 P ->
    d12 Q = d21 Q ->
    p0 + p1 = 1 ->
    dn3 y = 0 ->
    (dPnext1 B P A Q u = dPnext2 B P A Q u) /\
    (d12 (dPnext2 B P A Q u) = d21 (dPnext2 B P A Q u)) /\
    (dPnext2 1 P A Q u =
      dadd2 P
        (dadd2 (dmul2 P (dtrans2 A))
          (dadd2 (dmul2 A P) (dsub2 Q (douter2 u u))))) /\
    (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
     p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
     =
     p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
     (p0 * m0 + p1 * m1) ^ 2) /\
    (dfrob2 (dmul2 (dtrans2 Phi) (dmul2 V Psi))
            (dmul2 (dtrans2 Phi) (dmul2 V Psi))
     =
     dtrace2
       (dmul2
         (dmul2
           (dmul2
             (dmul2 (dmul2 Phi (dtrans2 Phi)) V)
             Psi)
           (dtrans2 Psi))
         (dtrans2 V))) /\
    (dmacro_step x y = dmacro_add x (dmacro_noise_to_state y)).
Proof.
  intros B P A Q u Phi V Psi p0 p1 m0 m1 W0 W1 x y
         HB HP HQ Hsum Hmu.
  repeat split.
  - apply v0003_pnext_batch_equiv. exact HB.
  - apply v0003_pnext_sym; assumption.
  - apply v0003_pnext_at_one.
  - apply v0003_total_covariance. exact Hsum.
  - apply v0003_gram_isometry.
  - apply v0003_macro_step_noise_zero. exact Hmu.
Qed.
