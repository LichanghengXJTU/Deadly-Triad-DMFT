From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Lemma v0033_ngq_step06_scalar_aux :
  forall a b c d x1 x2 h1 h2 u1 u2 xh1 xh2 : R,
    a * d - b * c <> 0 ->
    let det := a * d - b * c in
    let lam1 := a * x1 + b * x2 in
    let lam2 := c * x1 + d * x2 in
    let i11 := d / det in
    let i12 := (- b) / det in
    let i21 := (- c) / det in
    let i22 := a / det in
    (- (1 / 2) * (lam1 * (i11 * lam1 + i12 * lam2) +
                  lam2 * (i21 * lam1 + i22 * lam2)))
    + (lam1 * x1 + lam2 * x2)
    + (- (h1 * x1 + h2 * x2) + (u1 * xh1 + u2 * xh2))
    =
    (1 / 2) * (x1 * lam1 + x2 * lam2)
    - (h1 * x1 + h2 * x2)
    + (u1 * xh1 + u2 * xh2).
Proof.
  intros a b c d x1 x2 h1 h2 u1 u2 xh1 xh2 Hdet.
  simpl.
  field; try exact Hdet; try lra.
Qed.

Theorem v0033_ngq_step06_weighted_macro_split :
  forall (B : nat)
         (q11 q12 q21 q22 : nat -> R)
         (x1 x2 h1 h2 u1 u2 xh1 xh2 : nat -> R),
    (forall b, (b < B)%nat -> q11 b * q22 b - q12 b * q21 b <> 0) ->
    sumN B (fun b =>
      let det := q11 b * q22 b - q12 b * q21 b in
      let lam1 := q11 b * x1 b + q12 b * x2 b in
      let lam2 := q21 b * x1 b + q22 b * x2 b in
      let i11 := q22 b / det in
      let i12 := (- (q12 b)) / det in
      let i21 := (- (q21 b)) / det in
      let i22 := q11 b / det in
      - (1 / 2) * (lam1 * (i11 * lam1 + i12 * lam2) +
                    lam2 * (i21 * lam1 + i22 * lam2)))
    + sumN B (fun b =>
      let lam1 := q11 b * x1 b + q12 b * x2 b in
      let lam2 := q21 b * x1 b + q22 b * x2 b in
      lam1 * x1 b + lam2 * x2 b)
    + sumN B (fun b =>
      - (h1 b * x1 b + h2 b * x2 b) + (u1 b * xh1 b + u2 b * xh2 b))
    =
    sumN B (fun b =>
      let lam1 := q11 b * x1 b + q12 b * x2 b in
      let lam2 := q21 b * x1 b + q22 b * x2 b in
      (1 / 2) * (x1 b * lam1 + x2 b * lam2)
      - (h1 b * x1 b + h2 b * x2 b)
      + (u1 b * xh1 b + u2 b * xh2 b)).
Proof.
  intros B q11 q12 q21 q22 x1 x2 h1 h2 u1 u2 xh1 xh2 Hdet.
  assert (Hsum :
    sumN B (fun b =>
      let det := q11 b * q22 b - q12 b * q21 b in
      let lam1 := q11 b * x1 b + q12 b * x2 b in
      let lam2 := q21 b * x1 b + q22 b * x2 b in
      let i11 := q22 b / det in
      let i12 := (- (q12 b)) / det in
      let i21 := (- (q21 b)) / det in
      let i22 := q11 b / det in
      - (1 / 2) * (lam1 * (i11 * lam1 + i12 * lam2) +
                    lam2 * (i21 * lam1 + i22 * lam2))
      + (lam1 * x1 b + lam2 * x2 b)
      + (- (h1 b * x1 b + h2 b * x2 b) + (u1 b * xh1 b + u2 b * xh2 b)))
    =
    sumN B (fun b =>
      let lam1 := q11 b * x1 b + q12 b * x2 b in
      let lam2 := q21 b * x1 b + q22 b * x2 b in
      (1 / 2) * (x1 b * lam1 + x2 b * lam2)
      - (h1 b * x1 b + h2 b * x2 b)
      + (u1 b * xh1 b + u2 b * xh2 b))).
  { apply sumN_ext.
    intros i Hi.
    simpl.
    exact (v0033_ngq_step06_scalar_aux
             (q11 i) (q12 i) (q21 i) (q22 i)
             (x1 i) (x2 i) (h1 i) (h2 i) (u1 i) (u2 i)
             (xh1 i) (xh2 i) (Hdet i Hi)). }
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  exact Hsum.
Qed.
