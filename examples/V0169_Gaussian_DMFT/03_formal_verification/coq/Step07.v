From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_to3 (p : Param4) : Param3 :=
  mkParam3 (p4_w p) (p4_pi p) (p4_mu p).

Lemma step07_kernel_proj :
  forall (N : nat) (inv_N : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_N * sumN N (fun j : nat => Phi s j * (inv_N * sumN N (fun t : nat => Phi t j * c t)))
    = dot N (fun t : nat => gram_from_Phi N (inv_N * inv_N) Phi s t) c.
Proof.
  intros N inv_N Phi c s.
  unfold dot, gram_from_Phi.
  transitivity (inv_N * sumN N (fun j : nat => inv_N * (Phi s j * sumN N (fun t : nat => Phi t j * c t)))).
  { apply f_equal. apply sumN_ext; intros j Hj. ring. }
  rewrite sumN_scale_l.
  replace (inv_N * (inv_N * sumN N (fun j : nat => Phi s j * sumN N (fun t : nat => Phi t j * c t))))
    with ((inv_N * inv_N) * sumN N (fun j : nat => Phi s j * sumN N (fun t : nat => Phi t j * c t))).
  2: ring.
  assert (Hinner :
    sumN N (fun j : nat => Phi s j * sumN N (fun t : nat => Phi t j * c t))
    = sumN N (fun t : nat => sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
  {
    transitivity (sumN N (fun j : nat => sumN N (fun t : nat => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext; intros j Hj. rewrite sumN_scale_l. reflexivity. }
    transitivity (sumN N (fun t : nat => sumN N (fun j : nat => Phi s j * (Phi t j * c t)))).
    { apply sumN_comm. }
    apply sumN_ext; intros t Ht.
    transitivity (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext; intros j Hj. ring. }
    rewrite sumN_scale_r.
    reflexivity.
  }
  rewrite Hinner.
  rewrite <- (sumN_scale_l N (inv_N * inv_N) (fun t : nat => sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
  apply sumN_ext; intros t Ht. ring.
Qed.

Theorem v0169_step07_causal_saddle_reduction :
  forall
    (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu
     cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (Phi Psi : Mat) (c_w c_pi c_mu c_eta : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
       = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
         (step07_to3 X4) (step07_to3 Xhat4)
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
       = - B_r * (LUwd * r_wD N KB inv_sN gamma w_R
                    (p_w (step07_to3 X4)) (p_w (step07_to3 Xhat4))
          + LUwt * r_wtau N M KB inv_sM
                    (p_w (step07_to3 Xhat4))
                    (p_pi (step07_to3 X4))
                    (p_mu (step07_to3 X4))
          + LUpd * r_piD N M KB inv_sN gamma w_R
                    (p_w (step07_to3 X4))
                    (p_pi (step07_to3 Xhat4))
          + LUpt * r_pitau M KB inv_sM
                    (p_pi (step07_to3 X4))
                    (p_mu (step07_to3 X4))
                    (p_pi (step07_to3 Xhat4))
          + LUmd * r_muD N M KB inv_sN gamma w_R
                    (p_w (step07_to3 X4))
                    (p_mu (step07_to3 Xhat4))
          + LUmt * r_mutau M KB inv_sM
                    (p_pi (step07_to3 X4))
                    (p_mu (step07_to3 X4))
                    (p_mu (step07_to3 Xhat4)))
         - (1 / 2) * (
             kw ^ 2 * Qww * blin N N (mat_pp KB)
               (p_w (step07_to3 Xhat4)) (p_w (step07_to3 Xhat4))
           + kpi ^ 2 * Qpp * blin M M (mat_ss KB)
               (p_pi (step07_to3 Xhat4)) (p_pi (step07_to3 Xhat4))
           + kmu ^ 2 * Qmm * blin M M (mat_ss KB)
               (p_mu (step07_to3 Xhat4)) (p_mu (step07_to3 Xhat4))
           + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB)
               (p_w (step07_to3 Xhat4)) (p_pi (step07_to3 Xhat4))
           + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB)
               (p_w (step07_to3 Xhat4)) (p_mu (step07_to3 Xhat4))
           + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB)
               (p_pi (step07_to3 Xhat4)) (p_mu (step07_to3 Xhat4)))
    /\ (forall s : nat,
         inv_sN * sumN N (fun j : nat =>
           Phi s j * (inv_sN * sumN N (fun t : nat => Phi t j * c_w t)))
         = dot N (fun t : nat =>
             gram_from_Phi N (inv_sN * inv_sN) Phi s t) c_w)
    /\ (forall s : nat,
         inv_sM * sumN M (fun j : nat =>
           Psi s j * (inv_sM * sumN M (fun t : nat => Psi t j * c_pi t)))
         = dot M (fun t : nat =>
             gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_pi)
    /\ (forall s : nat,
         inv_sM * sumN M (fun j : nat =>
           Psi s j * (inv_sM * sumN M (fun t : nat => Psi t j * c_mu t)))
         = dot M (fun t : nat =>
             gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_mu)
    /\ (forall s : nat,
         inv_sM * sumN M (fun j : nat =>
           Psi s j * (inv_sM * sumN M (fun t : nat => Psi t j * c_eta t)))
         = dot M (fun t : nat =>
             gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_eta).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X4 Xhat4 Phi Psi c_w c_pi c_mu c_eta.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (step07_to3 X4) (step07_to3 Xhat4)) as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intro s. apply step07_kernel_proj.
  - intro s. apply step07_kernel_proj.
  - intro s. apply step07_kernel_proj.
  - intro s. apply step07_kernel_proj.
Qed.
