From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0031_step06_macro_action_three_part_split :
  forall (N B : nat) (Op : Type) (Phi : nat -> Op -> R)
         (O Otilde : nat -> Op) (L : nat -> R) (Skin iJetaeta : R),
    (sumN N (fun n => Phi n (O n) + L n)
     + sumN N (fun n => - L n + Phi n (Otilde n) - Phi n (O n))
     + (INR B * Skin + iJetaeta))
    = (sumN N (fun n => Phi n (Otilde n))
       + (INR B * Skin + iJetaeta)).
Proof.
  intros N B Op Phi O Otilde L Skin iJetaeta.
  rewrite <- (sumN_plus N
    (fun n => Phi n (O n) + L n)
    (fun n => - L n + Phi n (Otilde n) - Phi n (O n))).
  replace (sumN N
      (fun n => (Phi n (O n) + L n)
                + (- L n + Phi n (Otilde n) - Phi n (O n))))
    with (sumN N (fun n => Phi n (Otilde n)))
    by (apply sumN_ext; intros n Hn; ring).
  ring.
Qed.
