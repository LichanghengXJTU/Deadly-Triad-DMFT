From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0023_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (N M : nat)
         (Xhatw Xhatpi Xhatmu Xnw Xnpi Xnmu
          Xnextw Xnextpi Xnextmu
          Driftw Driftpi Driftmu
          zetaw zetapi zetamu : Vec),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((Htt / (Hdd * Htt - Hdt ^ 2)) * uD ^ 2
     + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
     + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * utau * uD
     + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau ^ 2
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (sumN N (fun j => Xhatw j * (Xnextw j - Xnw j))
     + sumN M (fun j => Xhatpi j * (Xnextpi j - Xnpi j))
     + sumN M (fun j => Xhatmu j * (Xnextmu j - Xnmu j))
     - (sumN N (fun j => Xhatw j * Driftw j)
        + sumN M (fun j => Xhatpi j * Driftpi j)
        + sumN M (fun j => Xhatmu j * Driftmu j))
     - (sumN N (fun j => Xhatw j * zetaw j)
        + sumN M (fun j => Xhatpi j * zetapi j)
        + sumN M (fun j => Xhatmu j * zetamu j))
     =
     sumN N (fun j => Xhatw j * (Xnextw j - (Xnw j + Driftw j + zetaw j)))
     + sumN M (fun j => Xhatpi j * (Xnextpi j - (Xnpi j + Driftpi j + zetapi j)))
     + sumN M (fun j => Xhatmu j * (Xnextmu j - (Xnmu j + Driftmu j + zetamu j)))).
Proof.
  intros Hdd Hdt Htt uD utau N M
         Xhatw Xhatpi Xhatmu Xnw Xnpi Xnmu
         Xnextw Xnextpi Xnextmu
         Driftw Driftpi Driftmu
         zetaw zetapi zetamu Hdet.
  split.
  - field; exact Hdet.
  - assert (Hsub : forall (n : nat) (x a b : Vec),
       sumN n (fun j => x j * (a j - b j)) =
       sumN n (fun j => x j * a j) - sumN n (fun j => x j * b j)).
    { intros n x a b.
      assert (Heq : sumN n (fun j => x j * (a j - b j)) =
                    sumN n (fun j => x j * a j - x j * b j)).
      { apply sumN_ext. intros i Hi. ring. }
      rewrite Heq.
      apply sumN_minus. }
    assert (Hadd3 : forall (n : nat) (x b c d : Vec),
       sumN n (fun j => x j * (b j + c j + d j)) =
       sumN n (fun j => x j * b j) +
       sumN n (fun j => x j * c j) +
       sumN n (fun j => x j * d j)).
    { intros n x b c d.
      assert (Heq : sumN n (fun j => x j * (b j + c j + d j)) =
                    sumN n (fun j => x j * b j + (x j * c j + x j * d j))).
      { apply sumN_ext. intros i Hi. ring. }
      rewrite Heq.
      rewrite sumN_plus.
      rewrite sumN_plus.
      ring. }
    rewrite (Hsub N Xhatw Xnextw Xnw).
    rewrite (Hsub M Xhatpi Xnextpi Xnpi).
    rewrite (Hsub M Xhatmu Xnextmu Xnmu).
    rewrite (Hsub N Xhatw Xnextw (fun j => Xnw j + Driftw j + zetaw j)).
    rewrite (Hsub M Xhatpi Xnextpi (fun j => Xnpi j + Driftpi j + zetapi j)).
    rewrite (Hsub M Xhatmu Xnextmu (fun j => Xnmu j + Driftmu j + zetamu j)).
    rewrite (Hadd3 N Xhatw Xnw Driftw zetaw).
    rewrite (Hadd3 M Xhatpi Xnpi Driftpi zetapi).
    rewrite (Hadd3 M Xhatmu Xnmu Driftmu zetamu).
    ring.
Qed.
