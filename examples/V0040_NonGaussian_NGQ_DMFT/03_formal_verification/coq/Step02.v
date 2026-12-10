From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0040_ngq_step02_dirac_and_kesten_step :
  forall (rho delta R_act sig_pi2 feta Fcur phi psi inext gamma : R),
    (((feta * rho * delta * phi -
        feta * (rho * delta) * phi) *
       (Fcur * rho * delta * R_act * psi / sig_pi2) +
       feta * (rho * delta) * phi *
       (Fcur * rho * delta * R_act * psi / sig_pi2 -
        Fcur * (rho * delta * R_act / sig_pi2) * psi) = 0)
     /\
     ((inext + gamma * rho * Fcur - inext) *
        (inext + gamma * rho * Fcur + inext) -
      2 * gamma * rho * inext * Fcur -
      gamma ^ 2 * rho ^ 2 * Fcur ^ 2 = 0)).
Proof.
  intros rho delta R_act sig_pi2 feta Fcur phi psi inext gamma.
  split.
  - unfold Rdiv. ring.
  - ring.
Qed.
