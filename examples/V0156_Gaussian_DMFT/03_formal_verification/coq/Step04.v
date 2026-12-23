From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_v0156_cross_compact (nr nc : nat) (K : Mat) (U V : Vec) : R :=
  sumN nr (fun i => U i * sumN nc (fun j => K i j * V j)).

Definition step04_v0156_cross_expanded (nr nc : nat) (K : Mat) (U V : Vec) : R :=
  sumN nr (fun i => sumN nc (fun j => K i j * U i * V j)).

Lemma step04_v0156_cross_compact_eq_expanded :
  forall (nr nc : nat) (K : Mat) (U V : Vec),
    step04_v0156_cross_compact nr nc K U V =
    step04_v0156_cross_expanded nr nc K U V.
Proof.
  intros nr nc K U V.
  unfold step04_v0156_cross_compact, step04_v0156_cross_expanded.
  assert (Hsum :
    sumN nr (fun i => U i * sumN nc (fun j => K i j * V j)) =
    sumN nr (fun i => sumN nc (fun j => K i j * U i * V j))).
  { apply sumN_ext. intros i Hi.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros j Hj.
    ring. }
  exact Hsum.
Qed.

Definition step04_v0156_QA_compact (N M : nat) (KB : KernelBlocks)
    (Jp Jq Js : Vec) : R :=
    step04_v0156_cross_compact N N (mat_pp KB) Jp Jp
  + step04_v0156_cross_compact N N (mat_pp' KB) Jp Jq
  + step04_v0156_cross_compact N N (mat_pp' KB) Jq Jp
  + step04_v0156_cross_compact N N (mat_p'p' KB) Jq Jq
  + step04_v0156_cross_compact M M (mat_ss KB) Js Js.

Definition step04_v0156_QA_expanded (N M : nat) (KB : KernelBlocks)
    (Jp Jq Js : Vec) : R :=
    step04_v0156_cross_expanded N N (mat_pp KB) Jp Jp
  + step04_v0156_cross_expanded N N (mat_pp' KB) Jp Jq
  + step04_v0156_cross_expanded N N (mat_pp' KB) Jq Jp
  + step04_v0156_cross_expanded N N (mat_p'p' KB) Jq Jq
  + step04_v0156_cross_expanded M M (mat_ss KB) Js Js.

Theorem v0156_step04_gaussian_bilinear_expansion :
  forall (D Kdim : nat) (L_mat : Mat) (q Jp Jq Js : Vec) (KB : KernelBlocks),
    - (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) q
    /\
    - (1 / 2) * step04_v0156_QA_compact D Kdim KB Jp Jq Js
      = - (1 / 2) * step04_v0156_QA_expanded D Kdim KB Jp Jq Js.
Proof.
  intros D Kdim L_mat q Jp Jq Js KB.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (HQA :
      step04_v0156_QA_compact D Kdim KB Jp Jq Js =
      step04_v0156_QA_expanded D Kdim KB Jp Jq Js).
    { unfold step04_v0156_QA_compact, step04_v0156_QA_expanded.
      repeat rewrite step04_v0156_cross_compact_eq_expanded.
      reflexivity. }
    rewrite HQA. reflexivity.
Qed.
