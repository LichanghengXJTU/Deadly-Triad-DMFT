From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0208_step04_gaussian_bilinear_expansion :
  forall (N M : nat) (Kpp Kqq Kpq Kss : Mat)
         (Jphi Jphip Jpsi : Vec),
    - (1 / 2) *
      (dot N Jphi (fun l => sumN N (fun l' => Kpp l l' * Jphi l'))
       + dot N Jphip (fun l => sumN N (fun l' => Kqq l l' * Jphip l'))
       + 2 * dot N Jphi (fun l => sumN N (fun l' => Kpq l l' * Jphip l'))
       + dot M Jpsi (fun l => sumN M (fun l' => Kss l l' * Jpsi l')))
    =
    - (1 / 2) *
      (sumN N (fun l => sumN N (fun l' => Kpp l l' * (Jphi l * Jphi l')))
       + sumN N (fun l => sumN N (fun l' => Kqq l l' * (Jphip l * Jphip l')))
       + 2 * sumN N (fun l => sumN N (fun l' => Kpq l l' * (Jphi l * Jphip l')))
       + sumN M (fun l => sumN M (fun l' => Kss l l' * (Jpsi l * Jpsi l')))).
Proof.
  intros N M Kpp Kqq Kpq Kss Jphi Jphip Jpsi.
  assert (H1 : dot N Jphi (fun l => sumN N (fun l' => Kpp l l' * Jphi l'))
               = sumN N (fun l => sumN N (fun l' => Kpp l l' * (Jphi l * Jphi l')))).
  { unfold dot. apply sumN_ext. intros i Hi.
    rewrite <- (sumN_scale_l N (Jphi i) (fun l' => Kpp i l' * Jphi l')).
    apply sumN_ext. intros k Hk. ring. }
  assert (H2 : dot N Jphip (fun l => sumN N (fun l' => Kqq l l' * Jphip l'))
               = sumN N (fun l => sumN N (fun l' => Kqq l l' * (Jphip l * Jphip l')))).
  { unfold dot. apply sumN_ext. intros i Hi.
    rewrite <- (sumN_scale_l N (Jphip i) (fun l' => Kqq i l' * Jphip l')).
    apply sumN_ext. intros k Hk. ring. }
  assert (H3 : dot N Jphi (fun l => sumN N (fun l' => Kpq l l' * Jphip l'))
               = sumN N (fun l => sumN N (fun l' => Kpq l l' * (Jphi l * Jphip l')))).
  { unfold dot. apply sumN_ext. intros i Hi.
    rewrite <- (sumN_scale_l N (Jphi i) (fun l' => Kpq i l' * Jphip l')).
    apply sumN_ext. intros k Hk. ring. }
  assert (H4 : dot M Jpsi (fun l => sumN M (fun l' => Kss l l' * Jpsi l'))
               = sumN M (fun l => sumN M (fun l' => Kss l l' * (Jpsi l * Jpsi l')))).
  { unfold dot. apply sumN_ext. intros i Hi.
    rewrite <- (sumN_scale_l M (Jpsi i) (fun l' => Kss i l' * Jpsi l')).
    apply sumN_ext. intros k Hk. ring. }
  rewrite H1, H2, H3, H4.
  reflexivity.
Qed.
