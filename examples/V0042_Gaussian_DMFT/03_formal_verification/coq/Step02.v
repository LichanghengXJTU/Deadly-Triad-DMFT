From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_force_w (c : R) (rho Delta : R) (phi_s : Vec) : Vec :=
  fun j : nat => c * (rho * Delta * phi_s j).

Definition Step02_force_pi (c : R) (sig_pi rho Delta R_act : R) (psi_s : Vec) : Vec :=
  fun j : nat => c * (force_pi sig_pi rho Delta R_act * psi_s j).

Definition Step02_force_mu (c : R) (psi_s : Vec) : Vec :=
  fun j : nat => c * psi_s j.

Theorem v0042_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bnat : nat) (gamma eta_w eta_pi eta_mu B sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (rho_b Delta_b R_b : nat -> R) (phi_b psi_b : nat -> Vec),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    sig_pi <> 0 ->
    eta_mu = 0 ->
    dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) =
      G t1 (t2 t1)
    /\ proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j : nat => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))
    /\ (forall j : nat,
          sumN Bnat
            (fun b : nat =>
               Step02_force_w (eta_w / (B * sqrt (INR N)))
                 (rho_b b) (Delta_b b) (phi_b b) j) =
          eta_w / (B * sqrt (INR N)) *
            sumN Bnat (fun b : nat => rho_b b * Delta_b b * phi_b b j))
    /\ (forall j : nat,
          sumN Bnat
            (fun b : nat =>
               Step02_force_pi (eta_pi / (B * sqrt (INR M))) sig_pi
                 (rho_b b) (Delta_b b) (R_b b) (psi_b b) j) =
          eta_pi / (B * sqrt (INR M)) *
            sumN Bnat
              (fun b : nat =>
                 force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b j))
    /\ (forall j : nat,
          sumN Bnat
            (fun b : nat =>
               Step02_force_mu (eta_mu / (B * sqrt (INR M))) (psi_b b) j) = 0).
Proof.
  intros Y1 Y2 t1 t2 G N M Bnat gamma eta_w eta_pi eta_mu B sig_pi
         phi w w_R s s_next rho_b Delta_b R_b phi_b psi_b
         HN HM HB Hsig Heta_mu.
  split; [exact (eq06_dirac_embedding_elimination t1 t2 G) |].
  split; [exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN) |].
  split; [intros j; unfold Step02_force_w;
           exact (sumN_scale_l Bnat (eta_w / (B * sqrt (INR N)))
                    (fun b : nat => rho_b b * Delta_b b * phi_b b j)) |].
  split; [intros j; unfold Step02_force_pi;
           exact (sumN_scale_l Bnat (eta_pi / (B * sqrt (INR M)))
                    (fun b : nat =>
                       force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b j)) |].
  intros j.
  transitivity (sumN Bnat (fun _ : nat => 0)).
  - apply sumN_ext.
    intros b Hb.
    unfold Step02_force_mu, Rdiv.
    rewrite Heta_mu.
    rewrite Rmult_0_l.
    rewrite Rmult_0_l.
    reflexivity.
  - apply sumN_zero.
Qed.
