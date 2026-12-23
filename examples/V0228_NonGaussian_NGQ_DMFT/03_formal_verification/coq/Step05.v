From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0228_ngq_step05_trace_Q_parameters :
  forall (B : nat) (x c a : nat -> R) (kc ka : R),
    kc * kc *
      (sumN B (fun i => sumN B (fun j => c i * (1 + x i * x j) * c j))
       + sumN B (fun i => c i * c i))
    = kc * kc *
      (sumN B c * sumN B c
       + sumN B (fun i => x i * c i) * sumN B (fun i => x i * c i)
       + sumN B (fun i => c i * c i))
    /\
    ka * ka *
      (sumN B (fun i => sumN B (fun j => a i * (1 + x i * x j) * a j))
       + sumN B (fun i => a i * a i))
    = ka * ka *
      (sumN B a * sumN B a
       + sumN B (fun i => x i * a i) * sumN B (fun i => x i * a i)
       + sumN B (fun i => a i * a i))
    /\
    kc * ka *
      (sumN B (fun i => sumN B (fun j => c i * (1 + x i * x j) * a j))
       + sumN B (fun i => c i * a i))
    = kc * ka *
      (sumN B c * sumN B a
       + sumN B (fun i => x i * c i) * sumN B (fun i => x i * a i)
       + sumN B (fun i => c i * a i)).
Proof.
  intros B x c a kc ka.
  assert (Hgen : forall u v : nat -> R,
    sumN B (fun i => sumN B (fun j => u i * (1 + x i * x j) * v j))
      + sumN B (fun i => u i * v i)
    = sumN B u * sumN B v
      + sumN B (fun i => x i * u i) * sumN B (fun i => x i * v i)
      + sumN B (fun i => u i * v i)).
  { intros u v.
    set (Sv := sumN B v).
    set (Sxv := sumN B (fun j => x j * v j)).
    assert (Hinner : forall i,
      sumN B (fun j => u i * (1 + x i * x j) * v j)
      = u i * Sv + (x i * u i) * Sxv).
    { intro i.
      transitivity
        (sumN B (fun j => u i * v j + (x i * u i) * (x j * v j))).
      - apply sumN_ext; intros j Hj. ring.
      - rewrite sumN_plus.
        rewrite sumN_scale_l.
        rewrite sumN_scale_l.
        unfold Sv, Sxv; reflexivity.
    }
    assert (Houter :
      sumN B (fun i => sumN B (fun j => u i * (1 + x i * x j) * v j))
      = sumN B (fun i => u i * Sv + (x i * u i) * Sxv)).
    { apply sumN_ext. intros i Hi. exact (Hinner i). }
    rewrite Houter.
    rewrite sumN_plus.
    rewrite sumN_scale_r.
    rewrite sumN_scale_r.
    unfold Sv, Sxv; reflexivity.
  }
  split.
  - rewrite (Hgen c c). reflexivity.
  - split.
    + rewrite (Hgen a a). reflexivity.
    + rewrite (Hgen c a). reflexivity.
Qed.
