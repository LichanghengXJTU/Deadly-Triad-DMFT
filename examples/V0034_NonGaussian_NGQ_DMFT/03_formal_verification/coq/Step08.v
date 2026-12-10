From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0034_ngq_step08_functional_measure_pushforward :
  forall (sig_w2 sig_pi2 kappa Delta R m1 m2 p11 p21 : R),
    sig_w2 * sig_pi2 - kappa * kappa <> 0 ->
    (
      (sig_pi2 * Delta ^ 2 + (- kappa) * Delta * R + (- kappa) * R * Delta + sig_w2 * R ^ 2)
        / (sig_w2 * sig_pi2 - kappa * kappa)
      =
      (sig_pi2 * Delta ^ 2 - 2 * kappa * Delta * R + sig_w2 * R ^ 2)
        / (sig_w2 * sig_pi2 - kappa * kappa)
    )
    /\
    (
      p11 * m1 + p21 * m2 + ((1 - p11) * m1 + (1 - p21) * m2)
      = m1 + m2
    )
    /\
    (
      (1 / 2) *
        ((sig_pi2 * Delta ^ 2 - 2 * kappa * Delta * R + sig_w2 * R ^ 2)
          / (sig_w2 * sig_pi2 - kappa * kappa))
      =
      (sig_pi2 * Delta ^ 2 - 2 * kappa * Delta * R + sig_w2 * R ^ 2)
        / (2 * (sig_w2 * sig_pi2 - kappa * kappa))
    ).
Proof.
  intros sig_w2 sig_pi2 kappa Delta R m1 m2 p11 p21 Hdet.
  repeat split.
  - assert (Hnum :
      sig_pi2 * Delta ^ 2 + (- kappa) * Delta * R + (- kappa) * R * Delta + sig_w2 * R ^ 2
      =
      sig_pi2 * Delta ^ 2 - 2 * kappa * Delta * R + sig_w2 * R ^ 2) by ring.
    rewrite Hnum.
    reflexivity.
  - ring.
  - assert (H2 : 2 <> 0) by lra.
    unfold Rdiv.
    rewrite (Rinv_mult_distr 2 (sig_w2 * sig_pi2 - kappa * kappa) H2 Hdet).
    ring.
Qed.
