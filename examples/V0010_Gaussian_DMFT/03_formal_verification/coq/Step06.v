From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Definition v0010_step06_Spair (Fpair LambdaO : R) : R :=
  - Fpair + LambdaO.

Definition v0010_step06_SAC
    (Fpair Fhat LambdaOhat cw cpi cmu Xhat Rw Rpi Rmu : R) : R :=
  Fpair - Fhat - LambdaOhat
  + cw * Xhat * Rw
  + cpi * Xhat * Rpi
  + cmu * Xhat * Rmu.

Definition v0010_step06_Straj
    (Smicro LambdaOhat LambdaO cw cpi cmu Xhat Rw Rpi Rmu : R) : R :=
  Smicro + LambdaOhat - LambdaO
  - cw * Xhat * Rw
  - cpi * Xhat * Rpi
  - cmu * Xhat * Rmu.

Definition v0010_step06_SGA (Smicro Fhat : R) : R :=
  Smicro - Fhat.

Theorem v0010_step06_macro_action_three_part_split :
  forall (Smicro Fpair Fhat LambdaO LambdaOhat
          cw cpi cmu Xhat Rw Rpi Rmu : R),
    v0010_step06_Spair Fpair LambdaO
    + v0010_step06_SAC Fpair Fhat LambdaOhat cw cpi cmu Xhat Rw Rpi Rmu
    + v0010_step06_Straj Smicro LambdaOhat LambdaO cw cpi cmu Xhat Rw Rpi Rmu
    = v0010_step06_SGA Smicro Fhat.
Proof.
  intros Smicro Fpair Fhat LambdaO LambdaOhat
         cw cpi cmu Xhat Rw Rpi Rmu.
  unfold v0010_step06_Spair, v0010_step06_SAC,
         v0010_step06_Straj, v0010_step06_SGA.
  ring.
Qed.
