From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0065_ngq_step07_kernel_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN S (fun s' => gram_from_Phi N (inv_sN * inv_sN) Phi s s' * c s')
    = (inv_sN * inv_sN) * sumN N
        (fun j => Phi s j * sumN S (fun s' => Phi s' j * c s')).
Proof.
  intros N S inv_sN Phi c s.
  set (a := inv_sN * inv_sN).
  unfold gram_from_Phi.
  transitivity (sumN S
      (fun s' => a * ((sumN N (fun j => Phi s j * Phi s' j)) * c s'))).
  - apply sumN_ext; intros s' Hs'; ring.
  - transitivity (a * sumN S
        (fun s' => (sumN N (fun j => Phi s j * Phi s' j)) * c s')).
    + apply sumN_scale_l.
    + apply (f_equal (fun x : R => a * x)).
      transitivity (sumN S
          (fun s' => sumN N (fun j => (Phi s j * Phi s' j) * c s'))).
      * apply sumN_ext; intros s' Hs'; symmetry; apply sumN_scale_r.
      * transitivity (sumN N
            (fun j => sumN S (fun s' => (Phi s j * Phi s' j) * c s'))).
        -- apply (sumN_comm S N (fun s' j => (Phi s j * Phi s' j) * c s')).
        -- apply sumN_ext; intros j Hj.
           transitivity (sumN S (fun s' => Phi s j * (Phi s' j * c s'))).
           ++ apply sumN_ext; intros s' Hs'; ring.
           ++ apply sumN_scale_l.
Qed.
