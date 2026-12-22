From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_v0088_matvec (S : nat) (A : Mat) (c : Vec) : Vec :=
  fun s : nat => sumN S (fun t : nat => A s t * c t).

Definition step07_v0088_w_vec (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun s : nat => Phi s j * c s).

Definition step07_v0088_Vw_vec (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    inv_sN * sumN N (fun j : nat => Phi s j * step07_v0088_w_vec S N inv_sN Phi c j).

Lemma step07_v0088_kernel_span_projection :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_v0088_Vw_vec S N inv_sN Phi c s =
    step07_v0088_matvec S (gram_from_Phi N (inv_sN * inv_sN) Phi) c s.
Proof.
  intros S N inv_sN Phi c s.
  unfold step07_v0088_Vw_vec, step07_v0088_w_vec,
         step07_v0088_matvec, gram_from_Phi.
  transitivity
    ((inv_sN * inv_sN) *
      sumN S (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  - assert (H1 :
      sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
      = inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))).
    { rewrite <- (sumN_scale_l N inv_sN
          (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * c t))).
      apply sumN_ext. intros j Hj. ring. }
    rewrite H1.
    assert (H2 :
      sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))
      = sumN N (fun j : nat =>
          sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext. intros j Hj. symmetry.
      apply (sumN_scale_l S (Phi s j) (fun t : nat => Phi t j * c t)). }
    rewrite H2.
    rewrite sumN_comm.
    assert (H3 :
      sumN S (fun t : nat =>
        sumN N (fun j : nat => Phi s j * (Phi t j * c t)))
      = sumN S (fun t : nat =>
          (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    { apply sumN_ext. intros t Ht.
      rewrite <- (sumN_scale_r N (c t) (fun j : nat => Phi s j * Phi t j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite H3.
    ring.
  - symmetry.
    transitivity
      (sumN S (fun t : nat =>
        (inv_sN * inv_sN) *
          ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
    + apply sumN_ext. intros t Ht. ring.
    + apply sumN_scale_l.
Qed.

Theorem v0088_step07_causal_saddle_reduction :
  forall (S N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r OP0 L0 = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
      - B_r *
          (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
           LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
           LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
           LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
           LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
           LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)) -
        (1 / 2) *
          (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
           kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
           kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
           2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
           2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
           2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s : nat,
       step07_v0088_Vw_vec S N inv_sN Phi c_w s =
       step07_v0088_matvec S (gram_from_Phi N (inv_sN * inv_sN) Phi) c_w s) /\
    (forall s : nat,
       step07_v0088_Vw_vec S M inv_sM Psi c_pi s =
       step07_v0088_matvec S (gram_from_Phi M (inv_sM * inv_sM) Psi) c_pi s).
Proof.
  intros S N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi c_w c_pi.
  cbv zeta.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HSAC]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Htraj.
  - exact Hpair.
  - exact HSAC.
  - apply step07_v0088_kernel_span_projection.
  - apply step07_v0088_kernel_span_projection.
Qed.
