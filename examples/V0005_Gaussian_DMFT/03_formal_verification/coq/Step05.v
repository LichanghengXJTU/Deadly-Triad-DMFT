From Coq Require Import Reals Lra.
Open Scope R_scope.

Definition qform2 (k11 k12 k22 x1 x2 : R) : R :=
  x1 * x1 * k11 + 2 * x1 * x2 * k12 + x2 * x2 * k22.

Definition bform2 (k11 k12 k21 k22 x1 x2 y1 y2 : R) : R :=
  x1 * y1 * k11 + x1 * y2 * k12 + x2 * y1 * k21 + x2 * y2 * k22.

Definition qcross2 (k11 k12 k22 x1 x2 y1 y2 : R) : R :=
  x1 * y1 * k11 + x1 * y2 * k12 + x2 * y1 * k12 + x2 * y2 * k22.

Definition Scompact
  (ad1 ad2 at1 at2 fw1 fw2 fp1 fp2 fm1 fm2
   kdd11 kdd12 kdd22 kdt11 kdt12 kdt21 kdt22
   ktt11 ktt12 ktt22 kud11 kud12 kud21 kud22
   kup11 kup12 kup21 kup22 kum11 kum12 kum21 kum22
   k11 k12 k22 xw xp xm : R) : R :=
  ad1 * ad1 * kdd11 + 2 * ad1 * ad2 * kdd12 + ad2 * ad2 * kdd22
  + 2 * (ad1 * at1 * kdt11 + ad1 * at2 * kdt12
         + ad2 * at1 * kdt21 + ad2 * at2 * kdt22)
  + (at1 * at1 * ktt11 + 2 * at1 * at2 * ktt12
         + at2 * at2 * ktt22)
  + 2 * xw * (ad1 * fw1 * kud11 + ad1 * fw2 * kud12
         + ad2 * fw1 * kud21 + ad2 * fw2 * kud22)
  + 2 * xp * (ad1 * fp1 * kup11 + ad1 * fp2 * kup12
         + ad2 * fp1 * kup21 + ad2 * fp2 * kup22)
  + 2 * xm * (ad1 * fm1 * kum11 + ad1 * fm2 * kum12
         + ad2 * fm1 * kum21 + ad2 * fm2 * kum22)
  + xw * xw * (fw1 * fw1 * k11 + 2 * fw1 * fw2 * k12
         + fw2 * fw2 * k22)
  + 2 * xw * xp * (fw1 * fp1 * k11 + fw1 * fp2 * k12
         + fw2 * fp1 * k12 + fw2 * fp2 * k22)
  + 2 * xw * xm * (fw1 * fm1 * k11 + fw1 * fm2 * k12
         + fw2 * fm1 * k12 + fw2 * fm2 * k22)
  + xp * xp * (fp1 * fp1 * k11 + 2 * fp1 * fp2 * k12
         + fp2 * fp2 * k22)
  + 2 * xp * xm * (fp1 * fm1 * k11 + fp1 * fm2 * k12
         + fp2 * fm1 * k12 + fp2 * fm2 * k22)
  + xm * xm * (fm1 * fm1 * k11 + 2 * fm1 * fm2 * k12
         + fm2 * fm2 * k22).

Definition Sgrouped
  (ad1 ad2 at1 at2 fw1 fw2 fp1 fp2 fm1 fm2
   kdd11 kdd12 kdd22 kdt11 kdt12 kdt21 kdt22
   ktt11 ktt12 ktt22 kud11 kud12 kud21 kud22
   kup11 kup12 kup21 kup22 kum11 kum12 kum21 kum22
   k11 k12 k22 xw xp xm : R) : R :=
  qform2 kdd11 kdd12 kdd22 ad1 ad2
  + 2 * bform2 kdt11 kdt12 kdt21 kdt22 ad1 ad2 at1 at2
  + qform2 ktt11 ktt12 ktt22 at1 at2
  + 2 * (xw * bform2 kud11 kud12 kud21 kud22 ad1 ad2 fw1 fw2
         + xp * bform2 kup11 kup12 kup21 kup22 ad1 ad2 fp1 fp2
         + xm * bform2 kum11 kum12 kum21 kum22 ad1 ad2 fm1 fm2)
  + (xw * xw * qform2 k11 k12 k22 fw1 fw2
     + 2 * xw * xp * qcross2 k11 k12 k22 fw1 fw2 fp1 fp2
     + 2 * xw * xm * qcross2 k11 k12 k22 fw1 fw2 fm1 fm2
     + xp * xp * qform2 k11 k12 k22 fp1 fp2
     + 2 * xp * xm * qcross2 k11 k12 k22 fp1 fp2 fm1 fm2
     + xm * xm * qform2 k11 k12 k22 fm1 fm2).

Theorem v0005_step05_grouped_order_parameters :
  forall (ad1 ad2 at1 at2 fw1 fw2 fp1 fp2 fm1 fm2
          kdd11 kdd12 kdd22 kdt11 kdt12 kdt21 kdt22
          ktt11 ktt12 ktt22 kud11 kud12 kud21 kud22
          kup11 kup12 kup21 kup22 kum11 kum12 kum21 kum22
          k11 k12 k22 xw xp xm Gw1 Gw2 Gp1 Gp2 kc ka
          q11 q12 q22 : R),
    Scompact ad1 ad2 at1 at2 fw1 fw2 fp1 fp2 fm1 fm2
      kdd11 kdd12 kdd22 kdt11 kdt12 kdt21 kdt22
      ktt11 ktt12 ktt22 kud11 kud12 kud21 kud22
      kup11 kup12 kup21 kup22 kum11 kum12 kum21 kum22
      k11 k12 k22 xw xp xm
    = Sgrouped ad1 ad2 at1 at2 fw1 fw2 fp1 fp2 fm1 fm2
      kdd11 kdd12 kdd22 kdt11 kdt12 kdt21 kdt22
      ktt11 ktt12 ktt22 kud11 kud12 kud21 kud22
      kup11 kup12 kup21 kup22 kum11 kum12 kum21 kum22
      k11 k12 k22 xw xp xm
    /\
    qform2 q11 q12 q22 (kc * Gw1) (kc * Gw2)
      = (kc * kc) * qform2 q11 q12 q22 Gw1 Gw2
    /\
    qcross2 q11 q12 q22 (kc * Gw1) (kc * Gw2) (ka * Gp1) (ka * Gp2)
      = (kc * ka) * qcross2 q11 q12 q22 Gw1 Gw2 Gp1 Gp2
    /\
    qform2 q11 q12 q22 (ka * Gp1) (ka * Gp2)
      = (ka * ka) * qform2 q11 q12 q22 Gp1 Gp2.
Proof.
  intros.
  repeat split.
  - unfold Scompact, Sgrouped, qform2, bform2, qcross2.
    ring.
  - unfold qform2. ring.
  - unfold qcross2. ring.
  - unfold qform2. ring.
Qed.
