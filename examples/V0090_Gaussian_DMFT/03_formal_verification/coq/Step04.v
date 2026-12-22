From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step04_gaussian_complete_square :
  forall (Kvar Jcurr g : R),
    Kvar <> 0 ->
    - g ^ 2 / (2 * Kvar) - Jcurr * g =
    - (g + Kvar * Jcurr) ^ 2 / (2 * Kvar) + (Kvar * Jcurr ^ 2) / 2.
Proof.
  intros Kvar Jcurr g HK.
  assert (H2K : (2 * Kvar) <> 0) by (intro H; apply HK; lra).
  field; repeat split; try lra; try assumption.
Qed.

Lemma step04_bilinear_double_sum :
  forall (n : nat) (Kmat : Mat) (J : Vec),
    dot n J (fun i => sumN n (fun j => Kmat i j * J j)) =
    sumN n (fun i => sumN n (fun j => Kmat i j * J i * J j)).
Proof.
  intros n Kmat J.
  unfold dot.
  apply sumN_ext.
  intros i Hi.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step04_sumN_add4 :
  forall (n : nat) (f g h k : nat -> R),
    sumN n (fun i => f i + g i + h i + k i) =
    sumN n f + sumN n g + sumN n h + sumN n k.
Proof.
  intros n f g h k.
  assert (Hext :
    sumN n (fun i => f i + g i + h i + k i) =
    sumN n (fun i => (f i + g i) + (h i + k i)))
    by (apply sumN_ext; intros; ring).
  rewrite Hext.
  rewrite sumN_plus.
  rewrite sumN_plus.
  rewrite sumN_plus.
  ring.
Qed.

Definition step04_phi_pair (KB : KernelBlocks) (J0 J1 : Vec) (p q : nat) : R :=
  J0 p * J0 q * mat_pp KB p q
  + J0 p * J1 q * mat_pp' KB p q
  + J1 p * J0 q * mat_pp' KB q p
  + J1 p * J1 q * mat_p'p' KB p q.

Definition step04_S_GA_compact (N M : nat) (KB : KernelBlocks)
    (J0 J1 Js : Vec) : R :=
  - (1 / 2) * (
      sumN N (fun p => sumN N (fun q => step04_phi_pair KB J0 J1 p q))
    + sumN M (fun p => sumN M (fun q => Js p * Js q * mat_ss KB p q))
  ).

Definition step04_S_GA_block_expanded (N M : nat) (KB : KernelBlocks)
    (J0 J1 Js : Vec) : R :=
  - (1 / 2) * (
      sumN N (fun p => sumN N (fun q => J0 p * J0 q * mat_pp KB p q))
    + sumN N (fun p => sumN N (fun q => J0 p * J1 q * mat_pp' KB p q))
    + sumN N (fun p => sumN N (fun q => J1 p * J0 q * mat_pp' KB q p))
    + sumN N (fun p => sumN N (fun q => J1 p * J1 q * mat_p'p' KB p q))
    + sumN M (fun p => sumN M (fun q => Js p * Js q * mat_ss KB p q))
  ).

Lemma step04_S_GA_block_identity :
  forall (N M : nat) (KB : KernelBlocks) (J0 J1 Js : Vec),
    step04_S_GA_compact N M KB J0 J1 Js =
    step04_S_GA_block_expanded N M KB J0 J1 Js.
Proof.
  intros N M KB J0 J1 Js.
  unfold step04_S_GA_compact, step04_S_GA_block_expanded.
  assert (Hinner :
    sumN N (fun p => sumN N (fun q => step04_phi_pair KB J0 J1 p q)) =
    sumN N (fun p => sumN N (fun q => J0 p * J0 q * mat_pp KB p q))
    + sumN N (fun p => sumN N (fun q => J0 p * J1 q * mat_pp' KB p q))
    + sumN N (fun p => sumN N (fun q => J1 p * J0 q * mat_pp' KB q p))
    + sumN N (fun p => sumN N (fun q => J1 p * J1 q * mat_p'p' KB p q))).
  { transitivity
      (sumN N (fun p =>
        sumN N (fun q => J0 p * J0 q * mat_pp KB p q) +
        sumN N (fun q => J0 p * J1 q * mat_pp' KB p q) +
        sumN N (fun q => J1 p * J0 q * mat_pp' KB q p) +
        sumN N (fun q => J1 p * J1 q * mat_p'p' KB p q))).
    - apply sumN_ext; intros p Hp.
      unfold step04_phi_pair.
      rewrite step04_sumN_add4.
      reflexivity.
    - apply step04_sumN_add4. }
  rewrite Hinner.
  reflexivity.
Qed.

Theorem v0090_step04_gaussian_bilinear_expansion :
  (forall (Kvar Jcurr g : R),
      Kvar <> 0 ->
      - g ^ 2 / (2 * Kvar) - Jcurr * g =
      - (g + Kvar * Jcurr) ^ 2 / (2 * Kvar) + (Kvar * Jcurr ^ 2) / 2)
  /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec),
      - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall (n : nat) (Kmat : Mat) (J : Vec),
      dot n J (fun i => sumN n (fun j => Kmat i j * J j)) =
      sumN n (fun i => sumN n (fun j => Kmat i j * J i * J j)))
  /\
  (forall (N M : nat) (KB : KernelBlocks) (J0 J1 Js : Vec),
      step04_S_GA_compact N M KB J0 J1 Js =
      step04_S_GA_block_expanded N M KB J0 J1 Js).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros Kvar Jcurr g HK.
    exact (step04_gaussian_complete_square Kvar Jcurr g HK).
  - intros D K_dim L_mat q.
    exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - intros n Kmat J.
    exact (step04_bilinear_double_sum n Kmat J).
  - intros N M KB J0 J1 Js.
    exact (step04_S_GA_block_identity N M KB J0 J1 Js).
Qed.
