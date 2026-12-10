From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
Open Scope R_scope.

Fixpoint v0020_fsum (n : nat) (f : nat -> R) {struct n} : R :=
  match n with
  | O => 0
  | S k => v0020_fsum k f + f k
  end.

Lemma v0020_fsum_scale_r :
  forall (n : nat) (c : R) (f : nat -> R),
    v0020_fsum n (fun i : nat => f i * c) = v0020_fsum n f * c.
Proof.
  induction n as [| n IH]; intros c f.
  - simpl. ring.
  - simpl. rewrite IH. ring.
Qed.

Lemma v0020_fsum_div :
  forall (n : nat) (c : R) (f : nat -> R),
    v0020_fsum n (fun i : nat => f i / c) = v0020_fsum n f / c.
Proof.
  intros n c f.
  unfold Rdiv.
  apply v0020_fsum_scale_r.
Qed.

Record V0020Mat2 := V0020mkMat2 {
  v0020_t00 : R;
  v0020_t01 : R;
  v0020_t10 : R;
  v0020_t11 : R
}.

Definition v0020_mtrans (A : V0020Mat2) : V0020Mat2 :=
  match A with
  | V0020mkMat2 a b c d => V0020mkMat2 a c b d
  end.

Definition v0020_mmul (A B : V0020Mat2) : V0020Mat2 :=
  match A with
  | V0020mkMat2 a b c d =>
      match B with
      | V0020mkMat2 e f g h =>
          V0020mkMat2 (a * e + b * g) (a * f + b * h)
                      (c * e + d * g) (c * f + d * h)
      end
  end.

Definition v0020_mtrace (A : V0020Mat2) : R :=
  match A with
  | V0020mkMat2 a b c d => a + d
  end.

Definition v0020_diag2 (x y : R) : V0020Mat2 :=
  V0020mkMat2 x 0 0 y.

Definition v0020_Tmax (Rnum : nat) (I : R) : R :=
  ln (INR Rnum) / I.

Theorem v0020_ngq_step11_cramer_quenched_and_gram_isometry :
  (forall (Rnum n : nat) (irate : nat -> R),
      v0020_fsum Rnum (fun r : nat => exp ((- (INR n)) * irate r)) <> 0 ->
      v0020_fsum Rnum
        (fun q : nat =>
           exp ((- (INR n)) * irate q) /
           v0020_fsum Rnum
             (fun r : nat => exp ((- (INR n)) * irate r))) = 1)
  /\
  ((forall (Rnum : nat) (I : R),
       I <> 0 ->
       I * v0020_Tmax Rnum I = ln (INR Rnum))
   /\
   (forall (kh1 kh2 ks1 ks2 m00 m01 m10 m11 n00 n01 n10 n11 : R),
       v0020_mtrace
         (v0020_mmul
            (v0020_mmul
               (v0020_mmul (v0020_diag2 kh1 kh2)
                           (V0020mkMat2 m00 m01 m10 m11))
               (v0020_diag2 ks1 ks2))
            (v0020_mtrans
               (v0020_mmul
                  (v0020_mmul (v0020_diag2 kh1 kh2)
                              (V0020mkMat2 n00 n01 n10 n11))
                  (v0020_diag2 ks1 ks2))))
       =
       v0020_mtrace
         (v0020_mmul
            (v0020_mmul
               (v0020_mmul (v0020_diag2 (kh1 * kh1) (kh2 * kh2))
                           (V0020mkMat2 m00 m01 m10 m11))
               (v0020_diag2 (ks1 * ks1) (ks2 * ks2)))
            (v0020_mtrans (V0020mkMat2 n00 n01 n10 n11))))).
Proof.
  split.
  - intros Rnum n irate Hden.
    rewrite v0020_fsum_div.
    unfold Rdiv.
    apply Rinv_r.
    exact Hden.
  - split.
    + intros Rnum I HI.
      unfold v0020_Tmax.
      field; exact HI.
    + intros kh1 kh2 ks1 ks2 m00 m01 m10 m11 n00 n01 n10 n11.
      unfold v0020_mtrace, v0020_mmul, v0020_mtrans, v0020_diag2.
      simpl.
      ring.
Qed.
