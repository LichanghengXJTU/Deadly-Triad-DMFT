From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0045_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (b : nat),
    inv_sN * dot N
      (fun j => inv_sN * sumN B (fun b' => Phi b' j * c b'))
      (fun j => Phi b j)
    = sumN B (fun b' => gram_from_Phi N (inv_sN * inv_sN) Phi b b' * c b').
Proof.
  intros N B inv_sN Phi c b.
  unfold dot.
  assert (H1 :
    sumN N (fun j => (inv_sN * sumN B (fun b' => Phi b' j * c b')) * Phi b j)
    = inv_sN * sumN N (fun j => sumN B (fun b' => Phi b' j * c b') * Phi b j)).
  { transitivity
      (sumN N (fun j => inv_sN * (sumN B (fun b' => Phi b' j * c b') * Phi b j))).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - apply sumN_scale_l.
  }
  rewrite H1.
  rewrite <- (Rmult_assoc inv_sN inv_sN
    (sumN N (fun j => sumN B (fun b' => Phi b' j * c b') * Phi b j))).
  assert (H2 :
    sumN N (fun j => sumN B (fun b' => Phi b' j * c b') * Phi b j)
    = sumN N (fun j => sumN B (fun b' => (Phi b' j * c b') * Phi b j))).
  { apply sumN_ext.
    intros j Hj.
    symmetry.
    apply sumN_scale_r.
  }
  rewrite H2.
  rewrite (sumN_comm N B (fun j b' => (Phi b' j * c b') * Phi b j)).
  assert (H3 : forall b',
    sumN N (fun j => (Phi b' j * c b') * Phi b j)
    = sumN N (fun j => Phi b j * Phi b' j) * c b').
  { intros b'.
    transitivity (sumN N (fun j => (Phi b j * Phi b' j) * c b')).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - apply sumN_scale_r.
  }
  rewrite (sumN_ext B
    (fun b' => sumN N (fun j => (Phi b' j * c b') * Phi b j))
    (fun b' => sumN N (fun j => Phi b j * Phi b' j) * c b')
    (fun b' _ => H3 b')).
  assert (Hdist :
    (inv_sN * inv_sN) *
      sumN B (fun b' => sumN N (fun j => Phi b j * Phi b' j) * c b')
    = sumN B (fun b' =>
        (inv_sN * inv_sN) *
        (sumN N (fun j => Phi b j * Phi b' j) * c b'))).
  { symmetry.
    apply sumN_scale_l.
  }
  rewrite Hdist.
  apply sumN_ext.
  intros b' Hb'.
  unfold gram_from_Phi.
  unfold dot.
  ring.
Qed.
