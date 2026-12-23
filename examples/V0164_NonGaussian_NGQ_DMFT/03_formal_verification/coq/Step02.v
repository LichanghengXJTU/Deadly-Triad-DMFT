From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0164_ngq_step02_dirac_and_kesten_step :
  forall (N B : nat) (G : R -> R -> R) (t1 : R) (t2 : R -> R)
         (eta_w inv_sN : R) (Fw : nat -> R) (w : Vec) (phi : nat -> Vec)
         (i_t gamma rho Delta Ract sigpi F c_i c_j u_i u_j v_i v_j tau : R),
    sigpi <> 0 ->
    (dirac_eval G (fun H : R -> R -> R => H t1 (t2 t1)) =
       G t1 (t2 t1)) /\
    (dot N (fun j : nat =>
              w j + (eta_w * inv_sN / INR B) *
                    sumN B (fun b : nat => Fw b * phi b j))
           (fun _ : nat => 1) =
     dot N w (fun _ : nat => 1) +
     (eta_w * inv_sN / INR B) *
       sumN B (fun b : nat => Fw b * dot N (phi b) (fun _ : nat => 1))) /\
    (F * (rho * Delta) + rho * Delta * Ract / sigpi ^ 2 =
       rho * Delta * (F + Ract / sigpi ^ 2)) /\
    ((i_t + gamma * rho * F) ^ 2 =
       i_t ^ 2 + 2 * gamma * i_t * rho * F +
         (gamma ^ 2) * (rho ^ 2) * (F ^ 2)).
Proof.
  intros N B G t1 t2 eta_w inv_sN Fw w phi
         i_t gamma rho Delta Ract sigpi F c_i c_j u_i u_j v_i v_j tau Hsig.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dirac_eval; reflexivity.
  - unfold dot.
    assert (Hleft1 :
      sumN N (fun j : nat =>
        (w j + (eta_w * inv_sN / INR B) *
          sumN B (fun b : nat => Fw b * phi b j)) * 1) =
      sumN N (fun j : nat =>
        w j + (eta_w * inv_sN / INR B) *
          sumN B (fun b : nat => Fw b * phi b j))).
    { apply sumN_ext. intros j _. apply Rmult_1_r. }
    rewrite Hleft1.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    assert (Hcomm :
      sumN N (fun j : nat => sumN B (fun b : nat => Fw b * phi b j)) =
      sumN B (fun b : nat => sumN N (fun j : nat => Fw b * phi b j))).
    { apply sumN_comm. }
    rewrite Hcomm.
    assert (Hinner :
      sumN B (fun b : nat => sumN N (fun j : nat => Fw b * phi b j)) =
      sumN B (fun b : nat => Fw b * sumN N (fun j : nat => phi b j))).
    { apply sumN_ext. intros b _.
      rewrite sumN_scale_l. reflexivity. }
    rewrite Hinner.
    assert (HRw : sumN N (fun j : nat => w j * 1) = sumN N w).
    { apply sumN_ext. intros j _. apply Rmult_1_r. }
    rewrite HRw.
    assert (HRphi :
      sumN B (fun b : nat =>
        Fw b * sumN N (fun j : nat => phi b j * 1)) =
      sumN B (fun b : nat =>
        Fw b * sumN N (fun j : nat => phi b j))).
    { apply sumN_ext. intros b _.
      assert (Hphi1 :
        sumN N (fun j : nat => phi b j * 1) =
        sumN N (fun j : nat => phi b j)).
      { apply sumN_ext. intros j _. apply Rmult_1_r. }
      rewrite Hphi1. reflexivity. }
    rewrite HRphi.
    reflexivity.
  - assert (Hsig2 : sigpi ^ 2 <> 0) by (apply pow_nonzero; exact Hsig).
    field; repeat split; try assumption; try lra; try exact Hsig2.
  - pose proof
      (eq39_kesten_emphatic_trace_step_and_supercritical_l2
        i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as H39.
    exact (proj1 H39).
Qed.
