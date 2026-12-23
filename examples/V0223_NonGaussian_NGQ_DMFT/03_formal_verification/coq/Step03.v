From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record Step03_Block := mkStep03Block {
  Step03_F : R;
  Step03_Fnext : R;
  Step03_inext : R;
  Step03_rho : R;
  Step03_Delta : R;
  Step03_rstep : R;
  Step03_tau : R;
  Step03_bmu : R;
  Step03_bpi : R;
  Step03_Ract : R;
  Step03_Fhat : R;
  Step03_Dhat : R;
  Step03_tauhat : R;
  Step03_phi : Vec;
  Step03_phip : Vec;
  Step03_psi : Vec
}.

Definition Step03_aw (N : nat) (X Y Xhat : Param3) : R :=
  dot N (p_w Xhat) (fun j => p_w Y j - p_w X j).

Definition Step03_api (M : nat) (etapi lambda : R) (X Y Xhat : Param3) : R :=
  dot M (p_pi Xhat)
    (fun j =>
       p_pi Y j - (1 - etapi * lambda) * p_pi X j
       - etapi * lambda * p_mu X j).

Definition Step03_amu (M : nat) (etamu : R) (X Y Xhat : Param3) : R :=
  dot M (p_mu Xhat)
    (fun j =>
       p_mu Y j - etamu * p_pi X j - (1 - etamu) * p_mu X j).

Definition Step03_wphi_hat (N : nat) (Xhat : Param3) (blk : Step03_Block) : R :=
  dot N (p_w Xhat) (Step03_phi blk).

Definition Step03_wphi (N : nat) (X : Param3) (blk : Step03_Block) : R :=
  dot N (p_w X) (Step03_phi blk).

Definition Step03_wphip (N : nat) (X : Param3) (blk : Step03_Block) : R :=
  dot N (p_w X) (Step03_phip blk).

Definition Step03_pipsi_hat (M : nat) (Xhat : Param3) (blk : Step03_Block) : R :=
  dot M (p_pi Xhat) (Step03_psi blk).

Definition Step03_thpi_psi (M : nat) (X : Param3) (blk : Step03_Block) : R :=
  dot M (p_pi X) (Step03_psi blk).

Definition Step03_thmu_psi (M : nat) (X : Param3) (blk : Step03_Block) : R :=
  dot M (p_mu X) (Step03_psi blk).

Definition Step03_cw (etaw k0 inv_BsN : R) (blk : Step03_Block) : R :=
  etaw * k0 * Step03_rho blk * Step03_Delta blk * inv_BsN.

Definition Step03_cpi (etapi inv_BsM : R) (blk : Step03_Block) : R :=
  etapi * Step03_F blk * Step03_rho blk * Step03_Delta blk
  * Step03_Ract blk * inv_BsM.

Definition Step03_CF (gamma : R) (blk : Step03_Block) : R :=
  Step03_Fnext blk - Step03_inext blk - gamma * Step03_rho blk * Step03_F blk.

Definition Step03_Delta_base (blk : Step03_Block) : R :=
  Step03_Delta blk - Step03_rstep blk.

Definition Step03_tau_base (blk : Step03_Block) : R :=
  Step03_tau blk - Step03_bmu blk + Step03_bpi blk.

Definition Step03_Delta_full (N : nat) (gamma inv_sN : R)
    (X : Param3) (blk : Step03_Block) : R :=
  Step03_Delta_base blk
  + inv_sN * Step03_wphi N X blk
  - gamma * inv_sN * Step03_wphip N X blk.

Definition Step03_tau_full (M : nat) (inv_sM : R)
    (X : Param3) (blk : Step03_Block) : R :=
  Step03_tau_base blk
  - inv_sM * Step03_thmu_psi M X blk
  + inv_sM * Step03_thpi_psi M X blk.

Definition Step03_delta_block
    (N M : nat) (gamma inv_sN inv_sM : R)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (X Xhat : Param3) (blk : Step03_Block) : R :=
  Step03_Dhat blk *
    (inv_sN * Step03_wphi N X blk
     - gamma * inv_sN * Step03_wphip N X blk)
  + Step03_tauhat blk *
    (- inv_sM * Step03_thmu_psi M X blk
     + inv_sM * Step03_thpi_psi M X blk)
  - Step03_cw etaw k0 inv_BsN blk * Step03_wphi_hat N Xhat blk
  - Step03_cpi etapi inv_BsM blk * Step03_pipsi_hat M Xhat blk.

Definition Step03_Jphi_term
    (N : nat) (inv_sN etaw k0 inv_BsN : R)
    (X Xhat : Param3) (blk : Step03_Block) : R :=
  Step03_cw etaw k0 inv_BsN blk * Step03_wphi_hat N Xhat blk
  - Step03_Dhat blk * inv_sN * Step03_wphi N X blk.

Definition Step03_Jphip_term
    (N : nat) (gamma inv_sN : R)
    (X : Param3) (blk : Step03_Block) : R :=
  gamma * Step03_Dhat blk * inv_sN * Step03_wphip N X blk.

Definition Step03_Jpsi_term
    (M : nat) (inv_sM etapi inv_BsM : R)
    (X Xhat : Param3) (blk : Step03_Block) : R :=
  Step03_cpi etapi inv_BsM blk * Step03_pipsi_hat M Xhat blk
  - Step03_tauhat blk * inv_sM *
      (Step03_thpi_psi M X blk - Step03_thmu_psi M X blk).

Definition Step03_Jterms_block
    (N M : nat) (gamma inv_sN inv_sM : R)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (X Xhat : Param3) (blk : Step03_Block) : R :=
  Step03_Jphi_term N inv_sN etaw k0 inv_BsN X Xhat blk
  + Step03_Jphip_term N gamma inv_sN X blk
  + Step03_Jpsi_term M inv_sM etapi inv_BsM X Xhat blk.

Lemma Step03_delta_J_zero :
  forall (N M : nat) (gamma inv_sN inv_sM : R)
         (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
         (X Xhat : Param3) (blk : Step03_Block),
    Step03_delta_block N M gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blk
    + Step03_Jterms_block N M gamma inv_sN inv_sM
        etaw k0 inv_BsN etapi inv_BsM X Xhat blk = 0.
Proof.
  intros.
  unfold Step03_delta_block, Step03_Jterms_block,
         Step03_Jphi_term, Step03_Jphip_term, Step03_Jpsi_term.
  ring.
Qed.

Definition Step03_skin_blocks
    (B : nat) (gamma : R) (blocks : nat -> Step03_Block) : R :=
  sumN B (fun b =>
      Step03_Fhat (blocks b) * Step03_CF gamma (blocks b)
    + Step03_Dhat (blocks b) * Step03_Delta_base (blocks b)
    + Step03_tauhat (blocks b) * Step03_tau_base (blocks b)).

Definition Step03_stot_blocks
    (N M B : nat)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (gamma inv_sN inv_sM : R)
    (X Xhat : Param3) (blocks : nat -> Step03_Block) : R :=
  sumN B (fun b =>
      Step03_Fhat (blocks b) * Step03_CF gamma (blocks b)
    + Step03_Dhat (blocks b) *
        Step03_Delta_full N gamma inv_sN X (blocks b)
    + Step03_tauhat (blocks b) *
        Step03_tau_full M inv_sM X (blocks b)
    - Step03_cw etaw k0 inv_BsN (blocks b)
        * Step03_wphi_hat N Xhat (blocks b)
    - Step03_cpi etapi inv_BsM (blocks b)
        * Step03_pipsi_hat M Xhat (blocks b)).

Definition Step03_delta_sum
    (N M B : nat) (gamma inv_sN inv_sM : R)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (X Xhat : Param3) (blocks : nat -> Step03_Block) : R :=
  sumN B (fun b =>
    Step03_delta_block N M gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat (blocks b)).

Definition Step03_Jsum
    (N M B : nat) (gamma inv_sN inv_sM : R)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (X Xhat : Param3) (blocks : nat -> Step03_Block) : R :=
  sumN B (fun b =>
    Step03_Jterms_block N M gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat (blocks b)).

Definition Step03_skin_bracket
    (N M B : nat) (etapi etamu lambda gamma : R)
    (X Xnext Xhat : Param3) (blocks : nat -> Step03_Block) : R :=
  Step03_aw N X Xnext Xhat
  + Step03_api M etapi lambda X Xnext Xhat
  + Step03_amu M etamu X Xnext Xhat
  + Step03_skin_blocks B gamma blocks.

Definition Step03_stot_bracket
    (N M B : nat)
    (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
    (etamu lambda gamma inv_sN inv_sM : R)
    (X Xnext Xhat : Param3) (blocks : nat -> Step03_Block) : R :=
  Step03_aw N X Xnext Xhat
  + Step03_api M etapi lambda X Xnext Xhat
  + Step03_amu M etamu X Xnext Xhat
  + Step03_stot_blocks N M B etaw k0 inv_BsN etapi inv_BsM
      gamma inv_sN inv_sM X Xhat blocks.

Lemma Step03_stot_blocks_decomp :
  forall (N M B : nat)
         (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
         (gamma inv_sN inv_sM : R)
         (X Xhat : Param3) (blocks : nat -> Step03_Block),
    Step03_stot_blocks N M B etaw k0 inv_BsN etapi inv_BsM
      gamma inv_sN inv_sM X Xhat blocks =
    Step03_skin_blocks B gamma blocks
    + Step03_delta_sum N M B gamma inv_sN inv_sM
        etaw k0 inv_BsN etapi inv_BsM X Xhat blocks.
Proof.
  intros.
  unfold Step03_stot_blocks, Step03_skin_blocks, Step03_delta_sum.
  rewrite <- sumN_plus.
  apply sumN_ext; intros b Hb.
  unfold Step03_delta_block, Step03_Delta_full, Step03_tau_full,
         Step03_Delta_base, Step03_tau_base.
  ring.
Qed.

Lemma Step03_delta_sum_J_zero :
  forall (N M B : nat) (gamma inv_sN inv_sM : R)
         (etaw k0 inv_BsN : R) (etapi inv_BsM : R)
         (X Xhat : Param3) (blocks : nat -> Step03_Block),
    Step03_delta_sum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks
    + Step03_Jsum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks = 0.
Proof.
  intros.
  unfold Step03_delta_sum, Step03_Jsum.
  rewrite <- sumN_plus.
  assert (Hext :
    sumN B (fun b : nat =>
      Step03_delta_block N M gamma inv_sN inv_sM
        etaw k0 inv_BsN etapi inv_BsM X Xhat (blocks b)
      + Step03_Jterms_block N M gamma inv_sN inv_sM
        etaw k0 inv_BsN etapi inv_BsM X Xhat (blocks b)) =
    sumN B (fun _ : nat => 0)).
  { apply sumN_ext; intros b Hb.
    apply Step03_delta_J_zero. }
  rewrite Hext.
  apply sumN_zero.
Qed.

Theorem v0223_ngq_step03_fourier_trace_split :
  forall (N M B : nat)
         (im etaw k0 inv_BsN etapi inv_BsM
          etamu lambda gamma inv_sN inv_sM : R)
         (X Xnext Xhat : Param3)
         (blocks : nat -> Step03_Block),
    - im * Step03_stot_bracket N M B etaw k0 inv_BsN etapi inv_BsM
                  etamu lambda gamma inv_sN inv_sM X Xnext Xhat blocks
    = (- im * Step03_skin_bracket N M B etapi etamu lambda gamma
                      X Xnext Xhat blocks)
      + im * Step03_Jsum N M B gamma inv_sN inv_sM
               etaw k0 inv_BsN etapi inv_BsM X Xhat blocks.
Proof.
  intros.
  assert (Hdec :=
    Step03_stot_blocks_decomp N M B etaw k0 inv_BsN etapi inv_BsM
      gamma inv_sN inv_sM X Xhat blocks).
  assert (HsumJ :
    Step03_delta_sum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks
    + Step03_Jsum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks = 0).
  { apply Step03_delta_sum_J_zero. }
  unfold Step03_stot_bracket, Step03_skin_bracket.
  rewrite Hdec.
  assert (Hneg :
    Step03_delta_sum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks
    = - Step03_Jsum N M B gamma inv_sN inv_sM
      etaw k0 inv_BsN etapi inv_BsM X Xhat blocks) by lra.
  rewrite Hneg.
  ring.
Qed.
