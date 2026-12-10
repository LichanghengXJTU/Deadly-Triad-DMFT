From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Lemma v0017_two_sector_force_rearrange :
  forall (D1 D2 a b F P : R),
    (a / D1) * F + (b / D2) * P =
    a * F / D1 + b * P / D2.
Proof.
  intros D1 D2 a b F P.
  unfold Rdiv.
  ring.
Qed.

Lemma v0017_sqrt_scale_var :
  forall (Bb a sB sN : R),
    sB * sB = Bb ->
    sB <> 0 -> sN <> 0 ->
    sB * (a / (Bb * sN)) = a / (sB * sN).
Proof.
  intros Bb a sB sN Hsq HsB HsN.
  rewrite <- Hsq.
  assert (HsB2 : sB * sB <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H | H].
    - exact (HsB H).
    - exact (HsB H). }
  assert (HsBsN : (sB * sB) * sN <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H | H].
    - exact (HsB2 H).
    - exact (HsN H). }
  assert (HsBN : sB * sN <> 0).
  { intro H.
    apply Rmult_integral in H.
    destruct H as [H | H].
    - exact (HsB H).
    - exact (HsN H). }
  field; nra.
Qed.

Lemma v0017_sqrt_scale_single :
  forall (B N : nat) (a : R),
    0 < INR B -> 0 < INR N ->
    sqrt (INR B) * (a / (INR B * sqrt (INR N))) =
    a / (sqrt (INR B) * sqrt (INR N)).
Proof.
  intros B N a HB HN.
  assert (Hsq : sqrt (INR B) * sqrt (INR B) = INR B).
  { apply sqrt_sqrt. lra. }
  assert (HsB : sqrt (INR B) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
  assert (HsN : sqrt (INR N) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
  exact (v0017_sqrt_scale_var (INR B) a (sqrt (INR B)) (sqrt (INR N)) Hsq HsB HsN).
Qed.

Lemma v0017_sqrt_scale_two :
  forall (B N M : nat) (a b : R),
    0 < INR B -> 0 < INR N -> 0 < INR M ->
    sqrt (INR B) * (a / (INR B * sqrt (INR N))) +
    sqrt (INR B) * (b / (INR B * sqrt (INR M))) =
    a / (sqrt (INR B) * sqrt (INR N)) +
    b / (sqrt (INR B) * sqrt (INR M)).
Proof.
  intros B N M a b HB HN HM.
  rewrite (v0017_sqrt_scale_single B N a HB HN).
  rewrite (v0017_sqrt_scale_single B M b HB HM).
  reflexivity.
Qed.

Theorem v0017_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (etaw etapi gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Fw Fpi : R)
         (n : nat) (f : nat -> nat) (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval n (fun y1 => dirac_eval (f y1) (fun y2 => G y1 y2)) = G n (f n)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                         gamma * dot N w (phi s_next))) /\
    ((etaw / (INR B * sqrt (INR N))) * Fw +
     (etapi / (INR B * sqrt (INR M))) * Fpi =
     etaw * Fw / (INR B * sqrt (INR N)) +
     etapi * Fpi / (INR B * sqrt (INR M))) /\
    (sqrt (INR B) * (etaw / (INR B * sqrt (INR N))) +
     sqrt (INR B) * (etapi / (INR B * sqrt (INR M))) =
     etaw / (sqrt (INR B) * sqrt (INR N)) +
     etapi / (sqrt (INR B) * sqrt (INR M))).
Proof.
  intros N M B etaw etapi gamma phi w w_R s s_next Fw Fpi n f G HN HM HB.
  split.
  - exact (@eq06_dirac_embedding_elimination nat nat n f G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + split.
      * exact (v0017_two_sector_force_rearrange
                 (INR B * sqrt (INR N))
                 (INR B * sqrt (INR M))
                 etaw etapi Fw Fpi).
      * exact (v0017_sqrt_scale_two B N M etaw etapi HB HN HM).
Qed.
