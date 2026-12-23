From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_rho_b
    (N : nat) (p : Param4) (psi : nat -> nat -> R) (rho : R) (b : nat) : R :=
  rho + dot N (p4_w p) (fun i => psi b i).

Definition step02_ract_b
    (N : nat) (p : Param4) (psi : nat -> nat -> R) (Ract : R) (b : nat) : R :=
  Ract + dot N (p4_pi p) (fun i => psi b i)
       - dot N (p4_mu p) (fun i => psi b i).

Definition step02_feta_b
    (N : nat) (p : Param4) (psi : nat -> nat -> R) (b : nat) : R :=
  1 + dot N (p4_aux p) (fun i => psi b i).

Theorem v0172_ngq_step02_dirac_and_kesten_step :
  let step02_dirac_token := @dirac_eval in
  let step02_dirac_elim_token := @eq06_dirac_embedding_elimination in
  forall (N B : nat) (p : Param4) (psi : nat -> nat -> R)
         (rho del Ract Fcur sigpi2 : R)
         (i_t gamma F c_i c_j u_i u_j v_i v_j tau : R),
    sigpi2 <> 0 ->
    (sumN B (fun b =>
        step02_rho_b N p psi rho b * del * step02_feta_b N p psi b +
        Fcur * (step02_rho_b N p psi rho b * del *
                step02_ract_b N p psi Ract b / sigpi2))
     =
     sumN B (fun b =>
        (step02_rho_b N p psi rho b * del / sigpi2) *
        (step02_feta_b N p psi b * sigpi2 +
         Fcur * step02_ract_b N p psi Ract b)))
    /\
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F +
      (gamma ^ 2) * (rho ^ 2) * (F ^ 2))
    /\
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
      ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
      (v_i * gamma * rho) * (F ^ 2))
    /\
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
      ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
      (v_i * v_j) * (F ^ 2)).
Proof.
  cbv zeta.
  intros N B p psi rho del Ract Fcur sigpi2
         i_t gamma F c_i c_j u_i u_j v_i v_j tau Hsig.
  pose proof (@eq06_dirac_embedding_elimination) as Hdirac.
  pose proof (eq39_kesten_emphatic_trace_step_and_supercritical_l2
                i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) as Heq39.
  cbv zeta in Heq39.
  destruct Heq39 as [HF [HcF [Hcc Hsuper]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply sumN_ext.
    intros b Hb.
    unfold step02_rho_b, step02_ract_b, step02_feta_b.
    field; repeat split; try assumption; try lra; try nra.
  - exact HF.
  - exact HcF.
  - exact Hcc.
Qed.
