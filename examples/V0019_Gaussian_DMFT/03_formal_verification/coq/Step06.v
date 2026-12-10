From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0019_cadd (x y : ComplexVal) : ComplexVal :=
  mkC (re_part x + re_part y) (im_part x + im_part y).

Definition v0019_i (r : R) : ComplexVal :=
  mkC 0 r.

Definition v0019_S_pair (B Phi PairO : R) : ComplexVal :=
  v0019_cadd (v0019_i ((B / 2) * Phi)) (v0019_i ((B / 2) * PairO)).

Definition v0019_S_AC (B PairO PairHatSum : R) : ComplexVal :=
  v0019_cadd (v0019_i ((-(B / 2)) * PairO)) (v0019_i ((1 / 2) * PairHatSum)).

Definition v0019_S_traj_sum (PairHatSum : R) (S_kin_sum : ComplexVal) : ComplexVal :=
  v0019_cadd S_kin_sum (v0019_i ((-(1 / 2)) * PairHatSum)).

Definition v0019_S_GA (B Phi : R) (S_kin_sum : ComplexVal) : ComplexVal :=
  v0019_cadd S_kin_sum (v0019_i ((B / 2) * Phi)).

Lemma v0019_complex_ext :
  forall a b : ComplexVal,
    re_part a = re_part b -> im_part a = im_part b -> a = b.
Proof.
  intros a b Hre Him.
  destruct a as [ar ai].
  destruct b as [br bi].
  simpl in *.
  rewrite Hre, Him.
  reflexivity.
Qed.

Theorem v0019_step06_macro_action_three_part_split :
  forall (B Phi PairO PairHatSum : R) (S_kin_sum : ComplexVal),
    v0019_cadd
      (v0019_cadd (v0019_S_pair B Phi PairO) (v0019_S_AC B PairO PairHatSum))
      (v0019_S_traj_sum PairHatSum S_kin_sum) =
    v0019_S_GA B Phi S_kin_sum.
Proof.
  intros B Phi PairO PairHatSum S_kin_sum.
  unfold v0019_S_pair, v0019_S_AC, v0019_S_traj_sum, v0019_S_GA,
         v0019_cadd, v0019_i.
  apply v0019_complex_ext.
  - simpl. ring.
  - simpl. ring.
Qed.
