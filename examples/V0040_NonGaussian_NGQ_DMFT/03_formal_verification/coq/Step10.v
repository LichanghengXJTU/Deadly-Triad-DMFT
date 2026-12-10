From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0040_ngq_step10_frechet_covariance_evolution :
  forall (w1 w2 w3 : R)
         (z11 z12 z21 z22 z31 z32 : R)
         (dz11 dz12 dz21 dz22 dz31 dz32 : R),
    w1 + w2 + w3 = 1 ->
    let zbar1 := w1 * z11 + w2 * z21 + w3 * z31 in
    let zbar2 := w1 * z12 + w2 * z22 + w3 * z32 in
    let dzbar1 := w1 * dz11 + w2 * dz21 + w3 * dz31 in
    let dzbar2 := w1 * dz12 + w2 * dz22 + w3 * dz32 in
    let r11 := z11 - zbar1 in
    let r12 := z12 - zbar2 in
    let r21 := z21 - zbar1 in
    let r22 := z22 - zbar2 in
    let r31 := z31 - zbar1 in
    let r32 := z32 - zbar2 in
    let q11 := dz11 - dzbar1 in
    let q12 := dz12 - dzbar2 in
    let q21 := dz21 - dzbar1 in
    let q22 := dz22 - dzbar2 in
    let q31 := dz31 - dzbar1 in
    let q32 := dz32 - dzbar2 in
    ((w1 * (z11 + dz11) + w2 * (z21 + dz21) + w3 * (z31 + dz31)
        = zbar1 + dzbar1) /\
     (w1 * (z12 + dz12) + w2 * (z22 + dz22) + w3 * (z32 + dz32)
        = zbar2 + dzbar2) /\
     (w1 * (r11 + q11) * (r11 + q11)
      + w2 * (r21 + q21) * (r21 + q21)
      + w3 * (r31 + q31) * (r31 + q31)
      =
      (w1 * r11 * r11 + w2 * r21 * r21 + w3 * r31 * r31)
      + (w1 * r11 * q11 + w2 * r21 * q21 + w3 * r31 * q31)
      + (w1 * r11 * q11 + w2 * r21 * q21 + w3 * r31 * q31)
      + (w1 * q11 * q11 + w2 * q21 * q21 + w3 * q31 * q31)) /\
     (w1 * (r11 + q11) * (r12 + q12)
      + w2 * (r21 + q21) * (r22 + q22)
      + w3 * (r31 + q31) * (r32 + q32)
      =
      (w1 * r11 * r12 + w2 * r21 * r22 + w3 * r31 * r32)
      + (w1 * r11 * q12 + w2 * r21 * q22 + w3 * r31 * q32)
      + (w1 * r12 * q11 + w2 * r22 * q21 + w3 * r32 * q31)
      + (w1 * q11 * q12 + w2 * q21 * q22 + w3 * q31 * q32)) /\
     (w1 * (r12 + q12) * (r11 + q11)
      + w2 * (r22 + q22) * (r21 + q21)
      + w3 * (r32 + q32) * (r31 + q31)
      =
      (w1 * r12 * r11 + w2 * r22 * r21 + w3 * r32 * r31)
      + (w1 * r12 * q11 + w2 * r22 * q21 + w3 * r32 * q31)
      + (w1 * r11 * q12 + w2 * r21 * q22 + w3 * r31 * q32)
      + (w1 * q12 * q11 + w2 * q22 * q21 + w3 * q32 * q31)) /\
     (w1 * (r12 + q12) * (r12 + q12)
      + w2 * (r22 + q22) * (r22 + q22)
      + w3 * (r32 + q32) * (r32 + q32)
      =
      (w1 * r12 * r12 + w2 * r22 * r22 + w3 * r32 * r32)
      + (w1 * r12 * q12 + w2 * r22 * q22 + w3 * r32 * q32)
      + (w1 * r12 * q12 + w2 * r22 * q22 + w3 * r32 * q32)
      + (w1 * q12 * q12 + w2 * q22 * q22 + w3 * q32 * q32))).
Proof.
  intros w1 w2 w3 z11 z12 z21 z22 z31 z32
         dz11 dz12 dz21 dz22 dz31 dz32 Hw.
  cbn zeta.
  repeat split; ring.
Qed.
