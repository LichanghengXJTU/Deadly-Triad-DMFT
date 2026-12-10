From Coq Require Import Reals Lra.
Open Scope R_scope.

Theorem v0020_ngq_step02_dirac_and_kesten_step :
  forall (kcrit kact GwBase GpiBase Ftr inext gamma rho Fcur : R),
    kcrit = 1 ->
    kact = Ftr ->
    Fcur = Ftr ->
    ((kcrit * GwBase - GwBase) +
       (kact * GpiBase - Ftr * GpiBase) = 0) /\
    ((inext + gamma * rho * Fcur) ^ 2 =
       inext ^ 2 + 2 * gamma * inext * rho * Fcur +
         gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros kcrit kact GwBase GpiBase Ftr inext gamma rho Fcur Hkc Hka Hcur.
  rewrite Hkc.
  rewrite Hka.
  rewrite Hcur.
  split; ring.
Qed.
