From Coq Require Import Reals Lra.
Open Scope R_scope.

Definition v0016_step06_coeff (B : R) : R :=
  1 / (2 * B).

Definition v0016_step06_Spair (lagO lagBatch : R) : R :=
  lagO - lagBatch.

Definition v0016_step06_SAC (Qop lagO : R) : R :=
  (- (1 / 2)) * Qop - lagO.

Definition v0016_step06_Straj
    (B rawSum Qop lagBatch srcSum : R) : R :=
  - v0016_step06_coeff B * rawSum +
  (1 / 2) * Qop + lagBatch + srcSum.

Definition v0016_step06_SGA (B rawSum srcSum : R) : R :=
  - v0016_step06_coeff B * rawSum + srcSum.

Theorem v0016_step06_macro_action_three_part_split :
  forall (B Qop rawSum lagO lagBatch srcSum : R),
    v0016_step06_Spair lagO lagBatch +
    v0016_step06_SAC Qop lagO +
    v0016_step06_Straj B rawSum Qop lagBatch srcSum =
    v0016_step06_SGA B rawSum srcSum.
Proof.
  intros B Qop rawSum lagO lagBatch srcSum.
  unfold v0016_step06_Spair, v0016_step06_SAC,
         v0016_step06_Straj, v0016_step06_SGA.
  ring.
Qed.
