From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_c_w (eta_w Bbatch : R) (N : nat) : R :=
  eta_w / (Bbatch * sqrt (INR N)).

Definition Step02_c_pi (eta_pi Bbatch : R) (M : nat) : R :=
  eta_pi / (Bbatch * sqrt (INR M)).

Definition Step02_kappa_w (eta_w Bbatch : R) (N : nat) : R :=
  sqrt Bbatch * Step02_c_w eta_w Bbatch N.

Definition Step02_kappa_pi (eta_pi Bbatch : R) (M : nat) : R :=
  sqrt Bbatch * Step02_c_pi eta_pi Bbatch M.

Theorem v0221_step02_dirac_embedding_and_td_decomp :
  forall (t1 : nat) (t2 : nat -> nat) (G : nat -> nat -> R)
         (N M : nat)
         (gamma eta_w eta_pi eta_mu Bbatch k0 rho Delta R_act sig_pi : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (phi_s psi_s : Vec) (p : Param3),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (dot N (p_w p)
         (fun i => Step02_kappa_w eta_w Bbatch N * k0 * rho * Delta * phi_s i) +
       dot M (p_pi p)
         (fun i => Step02_kappa_pi eta_pi Bbatch M * k0 *
                     force_pi sig_pi rho Delta R_act * psi_s i) +
       dot M (p_mu p) (fun _ : nat => 0) =
       eta_w * k0 * rho * Delta * dot N (p_w p) phi_s /
         (sqrt Bbatch * sqrt (INR N)) +
       eta_pi * k0 * force_pi sig_pi rho Delta R_act *
         dot M (p_pi p) psi_s /
         (sqrt Bbatch * sqrt (INR M))).
Proof.
  intros t1 t2 G N M gamma eta_w eta_pi eta_mu Bbatch k0 rho Delta R_act sig_pi
         phi w w_R s s_next phi_s psi_s p HN HM HB Hs.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hmu : dot M (p_mu p) (fun _ : nat => 0) = 0).
    { unfold dot.
      transitivity (sumN M (fun _ : nat => 0)).
      { apply sumN_ext. intros i Hi. ring. }
      { apply sumN_zero. } }
    assert (Hwscale :
      dot N (p_w p)
        (fun i => Step02_kappa_w eta_w Bbatch N * k0 * rho * Delta * phi_s i) =
      (Step02_kappa_w eta_w Bbatch N * k0 * rho * Delta) *
        dot N (p_w p) phi_s).
    { unfold dot.
      transitivity
        (sumN N
          (fun i => (Step02_kappa_w eta_w Bbatch N * k0 * rho * Delta) *
                      (p_w p i * phi_s i))).
      { apply sumN_ext. intros i Hi. ring. }
      { rewrite sumN_scale_l. reflexivity. } }
    assert (Hpiscale :
      dot M (p_pi p)
        (fun i => Step02_kappa_pi eta_pi Bbatch M * k0 *
                    force_pi sig_pi rho Delta R_act * psi_s i) =
      (Step02_kappa_pi eta_pi Bbatch M * k0 *
         force_pi sig_pi rho Delta R_act) *
        dot M (p_pi p) psi_s).
    { unfold dot.
      transitivity
        (sumN M
          (fun i => (Step02_kappa_pi eta_pi Bbatch M * k0 *
                       force_pi sig_pi rho Delta R_act) *
                      (p_pi p i * psi_s i))).
      { apply sumN_ext. intros i Hi. ring. }
      { rewrite sumN_scale_l. reflexivity. } }
    rewrite Hwscale, Hpiscale, Hmu.
    unfold Step02_kappa_w, Step02_kappa_pi, Step02_c_w, Step02_c_pi.
    set (sB := sqrt Bbatch).
    set (sN := sqrt (INR N)).
    set (sM := sqrt (INR M)).
    assert (HsBsq : sB * sB = Bbatch).
    { unfold sB. apply sqrt_sqrt. lra. }
    assert (HsBpos : 0 < sB).
    { unfold sB. apply sqrt_lt_R0. lra. }
    assert (HsNpos : 0 < sN).
    { unfold sN. apply sqrt_lt_R0. lra. }
    assert (HsMpos : 0 < sM).
    { unfold sM. apply sqrt_lt_R0. lra. }
    assert (HsBnz : sB <> 0).
    { apply Rgt_not_eq. lra. }
    assert (HsNnz : sN <> 0).
    { apply Rgt_not_eq. lra. }
    assert (HsMnz : sM <> 0).
    { apply Rgt_not_eq. lra. }
    rewrite <- HsBsq.
    field; repeat split;
      try lra; try nra; try assumption;
      try (apply Rgt_not_eq, sqrt_lt_R0; lra);
      try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; assumption).
Qed.
