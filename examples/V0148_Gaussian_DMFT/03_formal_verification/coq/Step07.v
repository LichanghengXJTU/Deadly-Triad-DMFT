From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_embed (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * c t).

Definition step07_project (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    sumN S (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Definition step07_reembed (N S : nat) (inv_sN : R) (Phi : Mat) (v : Vec) : Vec :=
  fun s : nat => inv_sN * sumN N (fun j : nat => Phi s j * v j).

Lemma step07_embed_project_identity :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_reembed N S inv_sN Phi (step07_embed N S inv_sN Phi c) s =
    step07_project N S inv_sN Phi c s.
Proof.
  intros N S inv_sN Phi c s.
  unfold step07_reembed, step07_embed, step07_project, gram_from_Phi.
  assert (H1 :
    sumN N (fun j : nat => Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t))) =
    inv_sN * sumN N (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * c t))).
  { transitivity
      (sumN N (fun j : nat =>
         inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * c t)))).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_l. }
  rewrite H1.
  assert (H2 :
    sumN N (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * c t)) =
    sumN S (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { transitivity
      (sumN N (fun j : nat =>
         sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
    - apply sumN_ext; intros j Hj.
      symmetry. apply sumN_scale_l.
    - rewrite sumN_comm.
      apply sumN_ext; intros t Ht.
      transitivity
        (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
      + apply sumN_ext; intros j Hj; ring.
      + apply sumN_scale_r. }
  rewrite H2.
  replace (inv_sN *
           (inv_sN *
            sumN S (fun t : nat =>
              sumN N (fun j : nat => Phi s j * Phi t j) * c t)))
    with ((inv_sN * inv_sN) *
          sumN S (fun t : nat =>
            sumN N (fun j : nat => Phi s j * Phi t j) * c t)) by ring.
  transitivity
    (sumN S (fun t : nat =>
       (inv_sN * inv_sN) *
       (sumN N (fun j : nat => Phi s j * Phi t j) * c t))).
  - symmetry. apply sumN_scale_l.
  - apply sumN_ext; intros t Ht; ring.
Qed.

Theorem v0148_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (Phi Psi : Mat) (C : Param4)
    (s_w s_pi s_mu s_eta : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (step07_reembed N S inv_sN Phi
       (step07_embed N S inv_sN Phi (p4_w C)) s_w =
     step07_project N S inv_sN Phi (p4_w C) s_w) /\
    (step07_reembed M S inv_sM Psi
       (step07_embed M S inv_sM Psi (p4_pi C)) s_pi =
     step07_project M S inv_sM Psi (p4_pi C) s_pi) /\
    (step07_reembed M S inv_sM Psi
       (step07_embed M S inv_sM Psi (p4_mu C)) s_mu =
     step07_project M S inv_sM Psi (p4_mu C) s_mu) /\
    (step07_reembed M S inv_sM Psi
       (step07_embed M S inv_sM Psi (p4_aux C)) s_eta =
     step07_project M S inv_sM Psi (p4_aux C) s_eta).
Proof.
  intros N M S KB B_r inv_sN inv_sM
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         Phi Psi C s_w s_pi s_mu s_eta.
  set (X3 := mkParam3 (p4_w C) (p4_pi C) (p4_mu C)).
  set (Xhat3 := mkParam3 (p4_w C) (p4_pi C) (p4_aux C)).
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM
       0 0 0 0 0 0 0 0 0 0 0 0
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt
       (fun _ : nat => 0) X3 Xhat3) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [_ [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - apply step07_embed_project_identity.
  - apply step07_embed_project_identity.
  - apply step07_embed_project_identity.
  - apply step07_embed_project_identity.
Qed.
