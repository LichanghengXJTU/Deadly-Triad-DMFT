From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_feature (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN S (fun i => Phi i j * c i).

Definition Step07_proj (S N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_sN * sumN N (fun j => Phi i j * w j).

Lemma Step07_kernel_span :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    Step07_proj S N inv_sN Phi (Step07_feature S N inv_sN Phi c) i =
    sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi i t * c t).
Proof.
  intros S N inv_sN Phi c i.
  unfold Step07_proj, Step07_feature, gram_from_Phi.
  assert (Hpull :
    sumN N (fun j => Phi i j * (inv_sN * sumN S (fun k => Phi k j * c k)))
    = inv_sN * sumN N (fun j => Phi i j * sumN S (fun k => Phi k j * c k))).
  {
    transitivity
      (sumN N (fun j => inv_sN * (Phi i j * sumN S (fun k => Phi k j * c k)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l.
  }
  assert (Hswap :
    sumN N (fun j => Phi i j * sumN S (fun k => Phi k j * c k))
    = sumN S (fun k => sumN N (fun j => Phi i j * (Phi k j * c k)))).
  {
    transitivity
      (sumN N (fun j => sumN S (fun k => Phi i j * (Phi k j * c k)))).
    - apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l.
    - apply sumN_comm.
  }
  rewrite Hpull, Hswap.
  replace
    (inv_sN * (inv_sN * sumN S (fun k => sumN N (fun j => Phi i j * (Phi k j * c k)))))
    with
    ((inv_sN * inv_sN) * sumN S (fun k => sumN N (fun j => Phi i j * (Phi k j * c k))))
    by ring.
  rewrite <- (sumN_scale_l S (inv_sN * inv_sN)
    (fun k => sumN N (fun j => Phi i j * (Phi k j * c k)))).
  apply sumN_ext. intros t Ht.
  assert (Hinner :
    sumN N (fun j => Phi i j * (Phi t j * c t))
    = sumN N (fun j => (Phi i j * Phi t j) * c t)).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hinner, sumN_scale_r.
  ring.
Qed.

Theorem v0170_step07_causal_saddle_reduction :
  forall (S N M : nat)
         (inv_sN inv_sM : R)
         (Phi Psi : Mat)
         (C4 : Param4)
         (KB : KernelBlocks)
         (B_r gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (s : nat),
    (Step07_proj S N inv_sN Phi (Step07_feature S N inv_sN Phi (p4_w C4)) s =
      sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * p4_w C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_pi C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_pi C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_mu C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_mu C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_aux C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_aux C4 t)) /\
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
             + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
             + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
             + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                 + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                 + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))).
Proof.
  intros S N M inv_sN inv_sM Phi Psi C4 KB B_r gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat s.
  assert (H16 :=
    eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  cbv zeta in H16.
  destruct H16 as [H16_traj [H16_pair H16_ac]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply (Step07_kernel_span S N inv_sN Phi (p4_w C4) s).
  - apply (Step07_kernel_span S M inv_sM Psi (p4_pi C4) s).
  - apply (Step07_kernel_span S M inv_sM Psi (p4_mu C4) s).
  - apply (Step07_kernel_span S M inv_sM Psi (p4_aux C4) s).
  - exact H16_traj.
  - exact H16_pair.
  - exact H16_ac.
Qed.
