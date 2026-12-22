From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition step02_ceta (eta_f : R) (B M : nat) : R :=
  eta_f / (INR B * sqrt (INR M)).

Definition step02_Fw (c_w k_c rho Delta : R) : R :=
  c_w * k_c * rho * Delta.

Definition step02_Fpi (c_pi k_a sig_pi rho Delta R_act : R) : R :=
  c_pi * k_a * force_pi sig_pi rho Delta R_act.

Definition step02_g_eta (isrc gamma rho f_eta f_eta_next : R) : R :=
  isrc + gamma * rho * f_eta - f_eta_next.

Definition step02_Feta (c_eta g_eta : R) : R :=
  c_eta * g_eta.

Theorem v0014_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma sig_pi eta_w eta_pi eta_f k_c k_a rho Delta R_act
          isrc f_eta f_eta_next : R)
         (phi psi : nat -> Vec) (w w_R theta_pi theta_mu eta : Vec)
         (u : Vec) (s s_next : nat),
    0 < INR N ->
    ( dirac_eval (mkParam4 w theta_pi theta_mu eta)
        (fun X =>
           dirac_eval (p4_w X)
             (fun w_hat =>
                dot N w_hat (phi s) +
                force_pi sig_pi rho Delta R_act * dot N (p4_pi X) (psi s)))
      =
      dot N w (phi s) +
      force_pi sig_pi rho Delta R_act * dot N theta_pi (psi s) )
    /\
    ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next)) )
    /\
    ( dot N u (fun j =>
          step02_Fw (step02_cw eta_w B N) k_c rho Delta * phi s j +
          step02_Fpi (step02_cpi eta_pi B M) k_a sig_pi rho Delta R_act * psi s j +
          (0 : R) * theta_mu j +
          step02_Feta (step02_ceta eta_f B M)
            (step02_g_eta isrc gamma rho f_eta f_eta_next) * psi s_next j)
      =
      step02_Fw (step02_cw eta_w B N) k_c rho Delta * dot N u (phi s) +
      step02_Fpi (step02_cpi eta_pi B M) k_a sig_pi rho Delta R_act * dot N u (psi s) +
      0 * dot N u theta_mu +
      step02_Feta (step02_ceta eta_f B M)
        (step02_g_eta isrc gamma rho f_eta f_eta_next) * dot N u (psi s_next) ).
Proof.
  intros N M B gamma sig_pi eta_w eta_pi eta_f k_c k_a rho Delta R_act
         isrc f_eta f_eta_next phi psi w w_R theta_pi theta_mu eta u s s_next HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination
             (mkParam4 w theta_pi theta_mu eta)
             (fun X : Param4 => p4_w X)
             (fun (X : Param4) (w_hat : Vec) =>
                dot N w_hat (phi s) +
                force_pi sig_pi rho Delta R_act * dot N (p4_pi X) (psi s))).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - unfold dot.
    repeat rewrite <- sumN_scale_l.
    repeat rewrite <- sumN_plus.
    apply sumN_ext; intros j Hj; ring.
Qed.
