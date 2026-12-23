From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0193_ngq_step07_kernel_span_projection :
  forall (N M S_cnt n : nat) (inv_sN inv_sM eta_mu b_mu : R)
         (Phi Psi : Mat) (cw cp cmu ce : Vec) (s : nat),
    (inv_sN * sumN N
        (fun k => (inv_sN * sumN S_cnt (fun t => Phi t k * cw t)) * Phi s k)
     = sumN S_cnt
        (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw t))
    /\
    (inv_sM * sumN M
        (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * cp t)) * Psi s k)
     = sumN S_cnt
        (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cp t))
    /\
    ((1 - eta_mu) ^ n * b_mu +
       inv_sM * sumN M
         (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * cmu t)) * Psi s k)
     = (1 - eta_mu) ^ n * b_mu +
       sumN S_cnt
         (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmu t))
    /\
    (1 +
       inv_sM * sumN M
         (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * ce t)) * Psi s k)
     = 1 +
       sumN S_cnt
         (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * ce t)).
Proof.
  intros N M S_cnt n inv_sN inv_sM eta_mu b_mu Phi Psi cw cp cmu ce s.
  assert (Hker :
    forall (D : nat) (inv_sD : R) (X : Mat) (c : Vec) (s0 : nat),
      inv_sD * sumN D
        (fun k => (inv_sD * sumN S_cnt (fun t => X t k * c t)) * X s0 k)
      = sumN S_cnt
        (fun t => gram_from_Phi D (inv_sD * inv_sD) X s0 t * c t)).
  {
    intros D inv_sD X c s0.
    unfold gram_from_Phi.
    assert (HA :
      inv_sD * sumN D
        (fun k => (inv_sD * sumN S_cnt (fun t => X t k * c t)) * X s0 k)
      = sumN D
          (fun k => sumN S_cnt
             (fun t => (inv_sD * inv_sD) * (X s0 k * (X t k * c t))))).
    {
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros k Hk.
      rewrite <- sumN_scale_l.
      rewrite <- sumN_scale_r.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros t Ht.
      ring.
    }
    rewrite HA.
    rewrite (sumN_comm D S_cnt
      (fun k t => (inv_sD * inv_sD) * (X s0 k * (X t k * c t)))).
    apply sumN_ext; intros t Ht.
    rewrite sumN_scale_l.
    assert (Hinner :
      sumN D (fun k => X s0 k * (X t k * c t))
      = sumN D (fun k => (X s0 k * X t k) * c t)).
    {
      apply sumN_ext; intros k Hk; ring.
    }
    rewrite Hinner.
    rewrite sumN_scale_r.
    ring.
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact (Hker N inv_sN Phi cw s).
  - exact (Hker M inv_sM Psi cp s).
  - rewrite (Hker M inv_sM Psi cmu s). reflexivity.
  - rewrite (Hker M inv_sM Psi ce s). reflexivity.
Qed.
