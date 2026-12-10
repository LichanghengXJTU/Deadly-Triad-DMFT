From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition V0020_Gram (p q : R) : R := p * p + q * q.

Definition V0020_coeff (p q v1 v2 : R) : R :=
  (p * v1 + q * v2) / V0020_Gram p q.

Definition V0020_proj1 (p q v1 v2 : R) : R :=
  p * (p * v1 + q * v2) / V0020_Gram p q.

Definition V0020_proj2 (p q v1 v2 : R) : R :=
  q * (p * v1 + q * v2) / V0020_Gram p q.

Definition V0020_img1 (p q v1 v2 : R) : R :=
  p * V0020_coeff p q v1 v2.

Definition V0020_img2 (p q v1 v2 : R) : R :=
  q * V0020_coeff p q v1 v2.

Theorem v0020_ngq_step07_kernel_span_projection :
  forall (p q v1 v2 : R),
    V0020_Gram p q <> 0 ->
    V0020_proj1 p q v1 v2 = V0020_img1 p q v1 v2 /\
    V0020_proj2 p q v1 v2 = V0020_img2 p q v1 v2.
Proof.
  intros p q v1 v2 Hgram.
  unfold V0020_proj1, V0020_proj2, V0020_img1, V0020_img2,
         V0020_coeff, V0020_Gram in *.
  split; field; exact Hgram.
Qed.
