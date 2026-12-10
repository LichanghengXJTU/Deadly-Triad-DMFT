From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Record NGQ36Vec := ngq36_mkvec {
  ngq36_x : R;
  ngq36_y : R;
  ngq36_z : R
}.

Record NGQ36SymQ := ngq36_mksymq {
  ngq36_qww : R;
  ngq36_qwp : R;
  ngq36_qwe : R;
  ngq36_qpp : R;
  ngq36_qee : R
}.

Record NGQ36Mat := ngq36_mkmat {
  ngq36_m11 : R;
  ngq36_m12 : R;
  ngq36_m13 : R;
  ngq36_m21 : R;
  ngq36_m22 : R;
  ngq36_m23 : R;
  ngq36_m31 : R;
  ngq36_m32 : R;
  ngq36_m33 : R
}.

Definition ngq36_qmv (Q : NGQ36SymQ) (v : NGQ36Vec) : NGQ36Vec :=
  match v with
  | ngq36_mkvec x y z =>
      ngq36_mkvec
        (ngq36_qww Q * x + ngq36_qwp Q * y + ngq36_qwe Q * z)
        (ngq36_qwp Q * x + ngq36_qpp Q * y + 0 * z)
        (ngq36_qwe Q * x + 0 * y + ngq36_qee Q * z)
  end.

Definition ngq36_vadd (u v : NGQ36Vec) : NGQ36Vec :=
  match u, v with
  | ngq36_mkvec a b c, ngq36_mkvec d e f =>
      ngq36_mkvec (a + d) (b + e) (c + f)
  end.

Definition ngq36_dot (u v : NGQ36Vec) : R :=
  match u, v with
  | ngq36_mkvec a b c, ngq36_mkvec d e f =>
      a * d + b * e + c * f
  end.

Definition ngq36_mmv (M : NGQ36Mat) (v : NGQ36Vec) : NGQ36Vec :=
  match v with
  | ngq36_mkvec x y z =>
      ngq36_mkvec
        (ngq36_m11 M * x + ngq36_m12 M * y + ngq36_m13 M * z)
        (ngq36_m21 M * x + ngq36_m22 M * y + ngq36_m23 M * z)
        (ngq36_m31 M * x + ngq36_m32 M * y + ngq36_m33 M * z)
  end.

Theorem v0036_ngq_step06_weighted_macro_split :
  forall (Q : NGQ36SymQ) (L Hbar : NGQ36Vec) (Qinv : NGQ36Mat),
    (forall v : NGQ36Vec, ngq36_mmv Qinv (ngq36_qmv Q v) = v) ->
    (- (1/2) * ngq36_dot L (ngq36_qmv Q L)
     - ngq36_dot L Hbar
     + ngq36_dot L (ngq36_vadd Hbar (ngq36_qmv Q L))
     = (1/2) * ngq36_dot (ngq36_qmv Q L) (ngq36_mmv Qinv (ngq36_qmv Q L))).
Proof.
  intros Q L Hbar Qinv Hinv.
  pose proof (Hinv L) as HinvL.
  destruct Q as [qww qwp qwe qpp qee].
  destruct L as [lx ly lz].
  destruct Hbar as [hx hy hz].
  destruct Qinv as [i11 i12 i13 i21 i22 i23 i31 i32 i33].
  unfold ngq36_qmv, ngq36_mmv, ngq36_vadd, ngq36_dot in *.
  simpl in *.
  injection HinvL as Hi1 Hi2 Hi3.
  rewrite Hi1, Hi2, Hi3.
  field; lra.
Qed.
