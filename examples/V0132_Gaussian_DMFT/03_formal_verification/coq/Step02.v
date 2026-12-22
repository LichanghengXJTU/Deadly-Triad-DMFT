From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_wForce (cw f_eta rho Delta : R) (phi_s : Vec) : Vec :=
  fun j : nat => cw * f_eta * rho * Delta * phi_s j.

Definition Step02_piForce
    (cpi f_eta rho Delta R_act sig_pi : R) (psi_s : Vec) : Vec :=
  fun j : nat =>
    cpi * f_eta * rho * Delta * R_act / (sig_pi ^ 2) * psi_s j.

Definition Step02_etaForce
    (ceta gamma rho f_eta f_eta_p : R) (psi_p : Vec) : Vec :=
  fun j : nat =>
    ceta * (gamma * rho * f_eta - f_eta_p) * psi_p j.

Definition Step02_force4Direct
    (cw cpi ceta gamma sig_pi rho Delta R_act f_eta f_eta_p : R)
    (phi_s psi_s psi_p : Vec) : Param4 :=
  mkParam4
    (Step02_wForce cw f_eta rho Delta phi_s)
    (Step02_piForce cpi f_eta rho Delta R_act sig_pi psi_s)
    (fun _ : nat => 0)
    (Step02_etaForce ceta gamma rho f_eta f_eta_p psi_p).

Definition Step02_force4Batch
    (kw kpi keta sqrtB gamma sig_pi rho Delta R_act f_eta f_eta_p : R)
    (phi_s psi_s psi_p : Vec) : Param4 :=
  mkParam4
    (Step02_wForce (kw / sqrtB) f_eta rho Delta phi_s)
    (Step02_piForce (kpi / sqrtB) f_eta rho Delta R_act sig_pi psi_s)
    (fun _ : nat => 0)
    (Step02_etaForce (keta / sqrtB) gamma rho f_eta f_eta_p psi_p).

Definition Step02_force4_inner (N M : nat) (F theta : Param4) : R :=
  dot N (p4_w F) (p4_w theta) +
  dot M (p4_pi F) (p4_pi theta) +
  dot M (p4_mu F) (p4_mu theta) +
  dot M (p4_aux F) (p4_aux theta).

Lemma Step02_dot_force_w_eq :
  forall (sz : nat) (cw kw sqrtB f_eta rho Delta : R)
         (phi_s v : Vec),
    sqrtB <> 0 ->
    kw = sqrtB * cw ->
    dot sz (Step02_wForce cw f_eta rho Delta phi_s) v =
    dot sz (Step02_wForce (kw / sqrtB) f_eta rho Delta phi_s) v.
Proof.
  intros sz cw kw sqrtB f_eta rho Delta phi_s v HSB Hkw.
  assert (Hc : kw / sqrtB = cw).
  { rewrite Hkw. field. exact HSB. }
  unfold dot, Step02_wForce.
  apply sumN_ext.
  intros j Hj.
  rewrite Hc.
  reflexivity.
Qed.

Lemma Step02_dot_force_pi_eq :
  forall (sz : nat) (cpi kpi sqrtB f_eta rho Delta R_act sig_pi : R)
         (psi_s v : Vec),
    sqrtB <> 0 ->
    kpi = sqrtB * cpi ->
    dot sz (Step02_piForce cpi f_eta rho Delta R_act sig_pi psi_s) v =
    dot sz (Step02_piForce (kpi / sqrtB) f_eta rho Delta R_act sig_pi psi_s) v.
Proof.
  intros sz cpi kpi sqrtB f_eta rho Delta R_act sig_pi psi_s v HSB Hkpi.
  assert (Hc : kpi / sqrtB = cpi).
  { rewrite Hkpi. field. exact HSB. }
  unfold dot, Step02_piForce.
  apply sumN_ext.
  intros j Hj.
  rewrite Hc.
  reflexivity.
Qed.

Lemma Step02_dot_force_eta_eq :
  forall (sz : nat) (ceta keta sqrtB gamma rho f_eta f_eta_p : R)
         (psi_p v : Vec),
    sqrtB <> 0 ->
    keta = sqrtB * ceta ->
    dot sz (Step02_etaForce ceta gamma rho f_eta f_eta_p psi_p) v =
    dot sz (Step02_etaForce (keta / sqrtB) gamma rho f_eta f_eta_p psi_p) v.
Proof.
  intros sz ceta keta sqrtB gamma rho f_eta f_eta_p psi_p v HSB Hketa.
  assert (Hc : keta / sqrtB = ceta).
  { rewrite Hketa. field. exact HSB. }
  unfold dot, Step02_etaForce.
  apply sumN_ext.
  intros j Hj.
  rewrite Hc.
  reflexivity.
Qed.

Theorem v0132_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (sig_pi rho Delta R_act cw cpi ceta f_eta f_eta_p : R)
         (sqrtB kw kpi keta : R)
         (phi_s psi_s psi_p : Vec)
         (theta : Param4),
    0 < INR N ->
    sqrtB <> 0 ->
    kw = sqrtB * cw ->
    kpi = sqrtB * cpi ->
    keta = sqrtB * ceta ->
    (dirac_eval t1
       (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
     G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    (Step02_force4_inner N M
       (Step02_force4Direct
          cw cpi ceta gamma sig_pi rho Delta R_act f_eta f_eta_p
          phi_s psi_s psi_p)
       theta =
     Step02_force4_inner N M
       (Step02_force4Batch
          kw kpi keta sqrtB gamma sig_pi rho Delta R_act f_eta f_eta_p
          phi_s psi_s psi_p)
       theta).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         sig_pi rho Delta R_act cw cpi ceta f_eta f_eta_p
         sqrtB kw kpi keta phi_s psi_s psi_p theta
         HN HSB Hkw Hkpi Hketa.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - assert (Hw :
      dot N (Step02_wForce cw f_eta rho Delta phi_s) (p4_w theta) =
      dot N (Step02_wForce (kw / sqrtB) f_eta rho Delta phi_s) (p4_w theta)).
    { apply Step02_dot_force_w_eq; assumption. }
    assert (Hpi :
      dot M (Step02_piForce cpi f_eta rho Delta R_act sig_pi psi_s) (p4_pi theta) =
      dot M (Step02_piForce (kpi / sqrtB) f_eta rho Delta R_act sig_pi psi_s) (p4_pi theta)).
    { apply Step02_dot_force_pi_eq; assumption. }
    assert (Heta :
      dot M (Step02_etaForce ceta gamma rho f_eta f_eta_p psi_p) (p4_aux theta) =
      dot M (Step02_etaForce (keta / sqrtB) gamma rho f_eta f_eta_p psi_p) (p4_aux theta)).
    { apply Step02_dot_force_eta_eq; assumption. }
    unfold Step02_force4_inner, Step02_force4Direct, Step02_force4Batch.
    cbn [p4_w p4_pi p4_mu p4_aux].
    rewrite Hw, Hpi, Heta.
    reflexivity.
Qed.
