From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection :
  forall (N Sdim : nat) (inv_s : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_s * dot N (fun j => Phi s j)
              (fun j => inv_s * sumN Sdim (fun a => Phi a j * c a))
    = dot Sdim (fun a => gram_from_Phi N (inv_s * inv_s) Phi s a) c.
Proof.
  intros N Sdim inv_s Phi c s.
  unfold dot, gram_from_Phi.
  assert (H1 : sumN N (fun j => Phi s j * (inv_s * sumN Sdim (fun a => Phi a j * c a)))
             = inv_s * sumN N (fun j => Phi s j * sumN Sdim (fun a => Phi a j * c a))).
  { transitivity (sumN N (fun j => inv_s * (Phi s j * sumN Sdim (fun a => Phi a j * c a)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite H1.
  replace (inv_s * (inv_s * sumN N (fun j => Phi s j * sumN Sdim (fun a => Phi a j * c a))))
    with ((inv_s * inv_s) * sumN N (fun j => Phi s j * sumN Sdim (fun a => Phi a j * c a))) by ring.
  assert (H2 : sumN N (fun j => Phi s j * sumN Sdim (fun a => Phi a j * c a))
             = sumN N (fun j => sumN Sdim (fun a => Phi s j * (Phi a j * c a)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  rewrite H2.
  rewrite sumN_comm.
  assert (H3 : sumN Sdim (fun a => sumN N (fun j => Phi s j * (Phi a j * c a)))
             = sumN Sdim (fun a => sumN N (fun j => Phi s j * Phi a j) * c a)).
  { apply sumN_ext. intros a Ha.
    transitivity (sumN N (fun j => (Phi s j * Phi a j) * c a)).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_r. }
  rewrite H3.
  assert (H4 : (inv_s * inv_s) *
               sumN Sdim (fun a => sumN N (fun j => Phi s j * Phi a j) * c a)
             = sumN Sdim (fun a => (inv_s * inv_s) *
                 (sumN N (fun j => Phi s j * Phi a j) * c a))).
  { symmetry. apply sumN_scale_l. }
  rewrite H4.
  apply sumN_ext. intros a Ha. ring.
Qed.

Theorem v0186_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cwv cpiv cmuv : Vec)
    (s_w s_pi s_mu : nat),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_collective_pair B_r OP0 L0 = 0 /\
    inv_sN * dot N (fun j => Phi s_w j)
      (fun j => inv_sN * sumN Sdim (fun a => Phi a j * cwv a)) =
      dot Sdim (fun a => gram_from_Phi N (inv_sN * inv_sN) Phi s_w a) cwv /\
    inv_sM * dot M (fun j => Psi s_pi j)
      (fun j => inv_sM * sumN Sdim (fun a => Psi a j * cpiv a)) =
      dot Sdim (fun a => gram_from_Phi M (inv_sM * inv_sM) Psi s_pi a) cpiv /\
    inv_sM * dot M (fun j => Psi s_mu j)
      (fun j => inv_sM * sumN Sdim (fun a => Psi a j * cmuv a)) =
      dot Sdim (fun a => gram_from_Phi M (inv_sM * inv_sM) Psi s_mu a) cmuv.
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi cwv cpiv cmuv s_w s_pi s_mu.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
    cbv zeta in Heq16.
    destruct Heq16 as [_ [Hpair _]].
    exact Hpair.
  - apply step07_kernel_projection.
  - apply step07_kernel_projection.
  - apply step07_kernel_projection.
Qed.
