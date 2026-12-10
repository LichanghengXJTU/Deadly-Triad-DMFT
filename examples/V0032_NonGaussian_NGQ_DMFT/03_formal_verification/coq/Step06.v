From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition step06_qform (N : nat) (Q : nat -> Vec) (x y : Vec) : R :=
  sumN N (fun i => x i * dot N (Q i) y).

Definition step06_barX (B : nat) (X : nat -> Vec) : Vec :=
  fun i => sumN B (fun b => X b i).

Lemma step06_sumN_mul_const_r : forall (n : nat) (f : nat -> R) (c : R),
  sumN n (fun i => f i * c) = sumN n f * c.
Proof.
  intros n f c.
  assert (Hext : sumN n (fun i => f i * c) = sumN n (fun i => c * f i)).
  { apply sumN_ext. intros i Hi. ring. }
  rewrite Hext.
  rewrite sumN_scale_l.
  ring.
Qed.

Lemma step06_dot_minus : forall (N : nat) (u v w : Vec),
  dot N u (fun j => v j - w j) = dot N u v - dot N u w.
Proof.
  intros N u v w.
  unfold dot.
  assert (Hext : sumN N (fun j => u j * (v j - w j)) =
                 sumN N (fun j => u j * v j - u j * w j)).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hext.
  rewrite sumN_minus.
  reflexivity.
Qed.

Lemma step06_qform_sum_left : forall (N B : nat) (Q : nat -> Vec)
  (X : nat -> Vec) (y : Vec),
  sumN B (fun b => step06_qform N Q (X b) y)
  = step06_qform N Q (step06_barX B X) y.
Proof.
  intros N B Q X y.
  unfold step06_qform, step06_barX.
  rewrite sumN_comm.
  apply sumN_ext. intros i Hi.
  rewrite step06_sumN_mul_const_r.
  reflexivity.
Qed.

Lemma step06_qform_right_sub : forall (N : nat) (Q : nat -> Vec)
  (x v w : Vec),
  step06_qform N Q x (fun j => v j - w j)
  = step06_qform N Q x v - step06_qform N Q x w.
Proof.
  intros N Q x v w.
  unfold step06_qform.
  assert (Hext : sumN N
       (fun i => x i * dot N (Q i) (fun j => v j - w j))
    = sumN N
       (fun i => x i * dot N (Q i) v - x i * dot N (Q i) w)).
  { apply sumN_ext. intros i Hi.
    rewrite step06_dot_minus. ring. }
  rewrite Hext.
  rewrite sumN_minus.
  reflexivity.
Qed.

Lemma step06_cross_identity : forall (N B : nat) (Q : nat -> Vec)
  (X : nat -> Vec),
  sumN B (fun b => step06_qform N Q (X b)
            (fun i => step06_barX B X i - X b i))
  = step06_qform N Q (step06_barX B X) (step06_barX B X)
    - sumN B (fun b => step06_qform N Q (X b) (X b)).
Proof.
  intros N B Q X.
  assert (Hext : sumN B
       (fun b => step06_qform N Q (X b)
          (fun i => step06_barX B X i - X b i))
    = sumN B
       (fun b => step06_qform N Q (X b) (step06_barX B X)
                 - step06_qform N Q (X b) (X b))).
  { apply sumN_ext. intros b Hb.
    rewrite step06_qform_right_sub.
    reflexivity. }
  rewrite Hext.
  rewrite sumN_minus.
  rewrite step06_qform_sum_left.
  reflexivity.
Qed.

Definition step06_S_pair (N B : nat) (Q : nat -> Vec) (C : R)
    (X : nat -> Vec) : R :=
  (1 / (2 * INR B)) *
    step06_qform N Q (step06_barX B X) (step06_barX B X) + C.

Definition step06_S_AC (N B : nat) (Q : nat -> Vec) (C : R)
    (X : nat -> Vec) : R :=
  - ((1 / (2 * INR B)) *
      sumN B (fun b => step06_qform N Q (X b) (X b))) - C.

Definition step06_S_traj (N B : nat) (Q : nat -> Vec) (SGA : nat -> R)
    (X : nat -> Vec) (b : nat) : R :=
  SGA b - (1 / (2 * INR B)) *
    step06_qform N Q (X b) (fun i => step06_barX B X i - X b i).

Lemma step06_split_algebra : forall (k b d c s : R),
  (k * b + c) + (- (k * d) - c) + (s - k * (b - d)) = s.
Proof.
  intros k b d c s.
  ring.
Qed.

Theorem v0032_ngq_step06_weighted_macro_split :
  forall (N B : nat) (Q : nat -> Vec) (X : nat -> Vec)
         (SGA : nat -> R) (C : R),
  (0 < B)%nat ->
  step06_S_pair N B Q C X + step06_S_AC N B Q C X +
    sumN B (fun b => step06_S_traj N B Q SGA X b)
  = sumN B SGA.
Proof.
  intros N B Q X SGA C HB.
  unfold step06_S_pair, step06_S_AC, step06_S_traj.
  set (k := 1 / (2 * INR B)).
  set (bq := step06_qform N Q (step06_barX B X) (step06_barX B X)).
  set (dd := sumN B (fun b => step06_qform N Q (X b) (X b))).
  set (ss := sumN B SGA).
  assert (Hcross : sumN B (fun b => step06_qform N Q (X b)
        (fun i => step06_barX B X i - X b i)) = bq - dd).
  { unfold bq, dd. apply step06_cross_identity. }
  assert (Htraj : sumN B (fun b => SGA b - k *
        step06_qform N Q (X b)
          (fun i => step06_barX B X i - X b i))
      = ss - k * sumN B (fun b =>
          step06_qform N Q (X b)
            (fun i => step06_barX B X i - X b i))).
  { unfold ss.
    rewrite sumN_minus.
    rewrite sumN_scale_l.
    reflexivity. }
  rewrite Htraj.
  rewrite Hcross.
  apply step06_split_algebra.
Qed.
