From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0254_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1))
  /\ (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
        0 < INR N ->
        proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next)))
  /\ (forall (sig_pi ka rho Delta R_act psi c_eta f_s gamma rho_f f_next psi_next : R),
        sig_pi <> 0 ->
        (sig_pi ^ 2 * (ka * force_pi sig_pi rho Delta R_act * psi) -
           ka * rho * Delta * R_act * psi)
        + (c_eta * (f_s + gamma * rho_f * rho - f_next) * psi_next
           - (c_eta * f_s * psi_next
              + c_eta * gamma * rho_f * rho * psi_next
              - c_eta * f_next * psi_next)) = 0).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros sig_pi ka rho Delta R_act psi c_eta f_s gamma rho_f f_next psi_next Hsig.
    assert (Hsig2 : sig_pi ^ 2 <> 0) by (intro Hsq; apply Hsig; nra).
    unfold force_pi.
    field; repeat split; try lra; try nra; try assumption.
Qed.
