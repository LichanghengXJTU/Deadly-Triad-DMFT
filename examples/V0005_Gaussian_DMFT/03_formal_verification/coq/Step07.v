From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Definition step07_pair_star (n : nat) (LambdaU : Vec) : R :=
  - sumN n (fun i : nat => LambdaU i * 0).

Definition step07_kernel_first
    (r p11 p12 p21 p22 c1 c2 : R) : Prop :=
  r * (p11 * (r * (p11 * c1 + p21 * c2))
       + p12 * (r * (p12 * c1 + p22 * c2)))
  = (1 / 2) * (((p11 * p11 + p12 * p12) * c1)
               + ((p11 * p21 + p12 * p22) * c2)).

Definition step07_kernel_second
    (r p11 p12 p21 p22 c1 c2 : R) : Prop :=
  r * (p21 * (r * (p11 * c1 + p21 * c2))
       + p22 * (r * (p12 * c1 + p22 * c2)))
  = (1 / 2) * (((p21 * p11 + p22 * p12) * c1)
               + ((p21 * p21 + p22 * p22) * c2)).

Theorem v0005_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (n : nat) (LambdaU : Vec)
         (r p11 p12 p21 p22 c1 c2 : R),
    r * r = 1 / 2 ->
    and
      (S_collective_pair B_r
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0)
      (and
        (step07_pair_star n LambdaU = 0)
        (and
          (step07_kernel_first r p11 p12 p21 p22 c1 c2)
          (step07_kernel_second r p11 p12 p21 p22 c1 c2))).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat n LambdaU
         r p11 p12 p21 p22 c1 c2 hr.
  repeat split.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - unfold step07_pair_star.
    replace (sumN n (fun i : nat => LambdaU i * 0))
      with (sumN n (fun _ : nat => 0))
      by (apply sumN_ext; intros i Hi; ring).
    rewrite sumN_zero. ring.
  - unfold step07_kernel_first.
    replace (r * (p11 * (r * (p11 * c1 + p21 * c2))
                  + p12 * (r * (p12 * c1 + p22 * c2))))
      with ((r * r) * (p11 * (p11 * c1 + p21 * c2)
                       + p12 * (p12 * c1 + p22 * c2)))
      by ring.
    rewrite hr. ring.
  - unfold step07_kernel_second.
    replace (r * (p21 * (r * (p11 * c1 + p21 * c2))
                  + p22 * (r * (p12 * c1 + p22 * c2))))
      with ((r * r) * (p21 * (p11 * c1 + p21 * c2)
                       + p22 * (p12 * c1 + p22 * c2)))
      by ring.
    rewrite hr. ring.
Qed.
