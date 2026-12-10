From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record VM2 := mkVM2 { vm11 : R; vm12 : R; vm21 : R; vm22 : R }.

Definition vm2_add (X Y : VM2) : VM2 :=
  mkVM2 (vm11 X + vm11 Y) (vm12 X + vm12 Y)
         (vm21 X + vm21 Y) (vm22 X + vm22 Y).

Definition vm2_sub (X Y : VM2) : VM2 :=
  mkVM2 (vm11 X - vm11 Y) (vm12 X - vm12 Y)
         (vm21 X - vm21 Y) (vm22 X - vm22 Y).

Definition vm2_scale (c : R) (X : VM2) : VM2 :=
  mkVM2 (c * vm11 X) (c * vm12 X) (c * vm21 X) (c * vm22 X).

Definition vm2_mul (X Y : VM2) : VM2 :=
  mkVM2 (vm11 X * vm11 Y + vm12 X * vm21 Y)
         (vm11 X * vm12 Y + vm12 X * vm22 Y)
         (vm21 X * vm11 Y + vm22 X * vm21 Y)
         (vm21 X * vm12 Y + vm22 X * vm22 Y).

Definition vm2_trans (X : VM2) : VM2 :=
  mkVM2 (vm11 X) (vm21 X) (vm12 X) (vm22 X).

Definition vm2_I : VM2 := mkVM2 1 0 0 1.

Definition vm2_noise_form1 (B : R) (P A Q BB : VM2) : VM2 :=
  vm2_add
    (vm2_add
       (vm2_add P (vm2_add (vm2_mul A P) (vm2_mul P (vm2_trans A))))
       (vm2_scale (1 / B) (vm2_sub Q BB)))
    (vm2_scale ((B - 1) / B) (vm2_mul (vm2_mul A P) (vm2_trans A))).

Definition vm2_noise_form2 (B : R) (P A Q BB : VM2) : VM2 :=
  vm2_add
    (vm2_mul (vm2_mul (vm2_add vm2_I A) P) (vm2_trans (vm2_add vm2_I A)))
    (vm2_scale (1 / B)
       (vm2_sub (vm2_sub Q BB) (vm2_mul (vm2_mul A P) (vm2_trans A)))).

Definition vm2_online_B1 (P A Q BB : VM2) : VM2 :=
  vm2_add
    (vm2_add
       (vm2_add P (vm2_mul A P))
       (vm2_mul P (vm2_trans A)))
    (vm2_sub Q BB).

Lemma vm2_ext : forall X Y : VM2,
  vm11 X = vm11 Y ->
  vm12 X = vm12 Y ->
  vm21 X = vm21 Y ->
  vm22 X = vm22 Y ->
  X = Y.
Proof.
  intros X Y H1 H2 H3 H4.
  destruct X as [x11 x12 x21 x22].
  destruct Y as [y11 y12 y21 y22].
  simpl in H1, H2, H3, H4.
  rewrite H1, H2, H3, H4.
  reflexivity.
Qed.

Lemma vm2_noise_form1_eq_form2 :
  forall (B : R) (P A Q BB : VM2),
    B <> 0 ->
    vm2_noise_form1 B P A Q BB = vm2_noise_form2 B P A Q BB.
Proof.
  intros B P A Q BB HB.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct BB as [b11 b12 b21 b22].
  apply vm2_ext;
    unfold vm2_noise_form1, vm2_noise_form2, vm2_add, vm2_sub,
      vm2_scale, vm2_mul, vm2_trans, vm2_I;
    simpl;
    field; try assumption; lra.
Qed.

Lemma vm2_noise_form2_B1_reduction :
  forall (P A Q BB : VM2),
    vm2_noise_form2 1 P A Q BB = vm2_online_B1 P A Q BB.
Proof.
  intros P A Q BB.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct BB as [b11 b12 b21 b22].
  apply vm2_ext;
    unfold vm2_noise_form2, vm2_online_B1, vm2_add, vm2_sub,
      vm2_scale, vm2_mul, vm2_trans, vm2_I;
    simpl;
    field; try assumption; lra.
Qed.

Lemma vm2_noise_form2_symm :
  forall (B : R) (P A Q BB : VM2),
    B <> 0 ->
    vm2_trans P = P ->
    vm2_trans Q = Q ->
    vm2_trans BB = BB ->
    vm2_trans (vm2_noise_form2 B P A Q BB) =
    vm2_noise_form2 B P A Q BB.
Proof.
  intros B P A Q BB HB HP HQ HBB.
  destruct P as [p11 p12 p21 p22].
  destruct A as [a11 a12 a21 a22].
  destruct Q as [q11 q12 q21 q22].
  destruct BB as [b11 b12 b21 b22].
  simpl in HP, HQ, HBB.
  assert (Hp21 : p21 = p12).
  { apply (f_equal vm12) in HP. simpl in HP. exact HP. }
  assert (Hq21 : q21 = q12).
  { apply (f_equal vm12) in HQ. simpl in HQ. exact HQ. }
  assert (Hb21 : b21 = b12).
  { apply (f_equal vm12) in HBB. simpl in HBB. exact HBB. }
  rewrite Hp21, Hq21, Hb21.
  apply vm2_ext;
    unfold vm2_noise_form2, vm2_add, vm2_sub, vm2_scale,
      vm2_mul, vm2_trans, vm2_I;
    simpl;
    field; try assumption; lra.
Qed.

Lemma v0021_total_covariance_law :
  forall p0 p1 m0 m1 W0 W1 : R,
    p0 + p1 = 1 ->
    p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
    p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2) =
    p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
    (p0 * m0 + p1 * m1) ^ 2.
Proof.
  intros p0 p1 m0 m1 W0 W1 Hp.
  assert (Hp1 : p1 = 1 - p0) by lra.
  rewrite Hp1.
  ring.
Qed.

Lemma v0021_markov_bridge :
  forall p0 p1 p00 p01 p10 p11 q00 q01 q10 q11 : R,
    (p0 * p00 + p1 * p10) * q00 +
    (p0 * p01 + p1 * p11) * q10 =
    p0 * (p00 * q00 + p01 * q10) +
    p1 * (p10 * q00 + p11 * q10).
Proof.
  intros.
  ring.
Qed.

Lemma v0021_gram_isometry :
  forall phi psi v : R,
    (phi * v * psi) * (phi * v * psi) =
    (phi * phi) * v * (psi * psi) * v.
Proof.
  intros.
  ring.
Qed.

Theorem v0021_step10_closed_macro_evolution_and_symmetry :
  forall (B : R) (P A Q BB : VM2),
    B <> 0 ->
    vm2_trans P = P ->
    vm2_trans Q = Q ->
    vm2_trans BB = BB ->
    and
      (vm2_noise_form1 B P A Q BB = vm2_noise_form2 B P A Q BB)
      (and
        (vm2_trans (vm2_noise_form2 B P A Q BB) =
         vm2_noise_form2 B P A Q BB)
        (and
          (forall (P2 A2 Q2 BB2 : VM2),
             vm2_noise_form2 1 P2 A2 Q2 BB2 =
             vm2_online_B1 P2 A2 Q2 BB2)
          (and
            (forall p0 p1 m0 m1 W0 W1 : R,
               p0 + p1 = 1 ->
               p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2) +
               p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2) =
               p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2) -
               (p0 * m0 + p1 * m1) ^ 2)
            (and
              (forall p0 p1 p00 p01 p10 p11 q00 q01 q10 q11 : R,
                 (p0 * p00 + p1 * p10) * q00 +
                 (p0 * p01 + p1 * p11) * q10 =
                 p0 * (p00 * q00 + p01 * q10) +
                 p1 * (p10 * q00 + p11 * q10))
              (forall phi psi v : R,
                 (phi * v * psi) * (phi * v * psi) =
                 (phi * phi) * v * (psi * psi) * v))))).
Proof.
  intros B P A Q BB HB HP HQ HBB.
  repeat split.
  - apply vm2_noise_form1_eq_form2.
    exact HB.
  - apply vm2_noise_form2_symm; assumption.
  - intros P2 A2 Q2 BB2.
    apply vm2_noise_form2_B1_reduction.
  - intros p0 p1 m0 m1 W0 W1 Hp.
    assert (Hp1 : p1 = 1 - p0) by lra.
    rewrite Hp1.
    ring.
  - intros. ring.
  - intros. ring.
Qed.
