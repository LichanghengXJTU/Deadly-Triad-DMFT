From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step02_dot_scale_l :
  forall (N : nat) (c : R) (u v : Vec),
    dot N u (fun j => c * v j) = c * dot N u v.
Proof.
  intros N c u v.
  unfold dot.
  transitivity (sumN N (fun j => (u j * v j) * c)).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_scale_r. ring.
Qed.

Lemma step02_dot_eta_diff :
  forall (M : nat) (eta_mu : R) (u v : Vec),
    dot M u (fun j => eta_mu * (v j - u j)) =
    eta_mu * dot M u v - eta_mu * dot M u u.
Proof.
  intros M eta_mu u v.
  unfold dot.
  transitivity (sumN M (fun j => eta_mu * (u j * v j - u j * u j))).
  - apply sumN_ext; intros j Hj; ring.
  - rewrite sumN_scale_l, sumN_minus. ring.
Qed.

Theorem v0151_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
          (G : Y1 -> Y2 -> R),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec)
          (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
  (forall (N M : nat)
          (rho Delta R_act fstar eta_w eta_pi eta_mu sig_pi B_batch : R)
          (p : Param3) (phi_s psi_s : Vec),
      dot N (p_w p) (fun j =>
          (eta_w / (B_batch * sqrt (INR N))) * (rho * Delta * phi_s j)) +
      dot M (p_pi p) (fun j =>
          (eta_pi / (B_batch * sqrt (INR M))) *
            (fstar * force_pi sig_pi rho Delta R_act * psi_s j)) +
      dot M (p_mu p) (fun j => eta_mu * (p_pi p j - p_mu p j)) =
      (eta_w / (B_batch * sqrt (INR N))) *
        dot N (p_w p) (fun j => rho * Delta * phi_s j) +
      (eta_pi / (B_batch * sqrt (INR M))) *
        dot M (p_pi p) (fun j =>
          fstar * force_pi sig_pi rho Delta R_act * psi_s j) +
      eta_mu * dot M (p_mu p) (p_pi p) -
      eta_mu * dot M (p_mu p) (p_mu p)).
Proof.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - intros Y1 Y2 t1 t2 G.
    apply eq06_dirac_embedding_elimination.
  - intros N gamma phi w w_R s s_next HN.
    exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - intros N M rho Delta R_act fstar eta_w eta_pi eta_mu sig_pi B_batch p phi_s psi_s.
    rewrite (step02_dot_scale_l N (eta_w / (B_batch * sqrt (INR N))) (p_w p) (fun j => rho * Delta * phi_s j)).
    rewrite (step02_dot_scale_l M (eta_pi / (B_batch * sqrt (INR M))) (p_pi p) (fun j => fstar * force_pi sig_pi rho Delta R_act * psi_s j)).
    rewrite (step02_dot_eta_diff M eta_mu (p_mu p) (p_pi p)).
    unfold Rminus.
    symmetry.
    apply Rplus_assoc.
Qed.
