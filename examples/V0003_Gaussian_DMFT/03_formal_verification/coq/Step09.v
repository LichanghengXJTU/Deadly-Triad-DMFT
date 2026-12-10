From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
Open Scope R_scope.

Definition v0003_quad_E1 (f : R -> R) : R :=
  (3 * f (-3) - 8 * f (-2) + 65 * f (-1)
   + 65 * f 1 - 8 * f 2 + 3 * f 3)%R.

Definition v0003_quad_E2 (f : R -> R -> R) : R :=
  v0003_quad_E1 (fun x => v0003_quad_E1 (fun y => f x y)).

Theorem v0003_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi mD mtau a b c d : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    (- xi ^ 2 / 2 +
       2 * (- (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
       - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
         (xi + 2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2) * tau) ^ 2 +
       tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2))
    /\
    (v0003_quad_E2 (fun z1 z2 =>
        ((mD + a * z1 + b * z2) ^ 2) *
        ((mtau + c * z1 + d * z2) ^ 2)) =
     14400 *
     ((mD ^ 2 + (a ^ 2 + b ^ 2)) * (mtau ^ 2 + (c ^ 2 + d ^ 2)) +
      4 * mD * mtau * (a * c + b * d) +
      2 * (a * c + b * d) ^ 2)).
Proof.
  intros sig_pi sig_mu tau xi mD mtau a b c d Hpi Hh.
  split.
  - destruct (eq22_action_exponent_p2_completion_of_squares
                sig_pi sig_mu tau xi Hpi Hh) as [Hmain _].
    exact Hmain.
  - unfold v0003_quad_E2, v0003_quad_E1.
    cbn.
    ring.
Qed.
