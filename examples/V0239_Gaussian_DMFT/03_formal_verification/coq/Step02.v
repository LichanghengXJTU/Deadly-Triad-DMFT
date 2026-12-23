From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step02_f_eta (M : nat) (eta psi : Vec) : R :=
  1 + dot M eta psi / sqrt (INR M).

Definition Step02_Fw_vec (cw rho f Delta : R) (phi_s : Vec) : Vec :=
  fun j => (cw * rho * f * Delta) * phi_s j.

Definition Step02_Fpi_vec (c_pi sig_pi rho Delta R_act f : R) (psi_s : Vec) : Vec :=
  fun j => (c_pi * force_pi sig_pi rho Delta R_act * f) * psi_s j.

Definition Step02_Feta_vec (c_eta gamma rho i_next f_mid f_next : R) (psi_next : Vec) : Vec :=
  fun j => (c_eta * (i_next + gamma * rho * f_mid - f_next)) * psi_next j.

Lemma Step02_dot_scale_l : forall (N : nat) (c : R) (f v : Vec),
  dot N (fun j => c * f j) v = c * dot N f v.
Proof.
  intros N c f v.
  unfold dot.
  transitivity (sumN N (fun j : nat => c * (f j * v j))).
  - apply sumN_ext. intros j Hj. ring.
  - apply sumN_scale_l.
Qed.

Theorem v0239_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma cw c_pi c_eta rho Delta R_act sig_pi i_next : R)
         (phi psi : nat -> Vec) (P : Param4) (w_R : Vec) (s s_next : nat)
         (v_w v_pi v_eta : Vec),
  0 < INR N ->
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\
  (proj_V N phi w_R s + gamma * proj_V N phi (p4_w P) s_next - proj_V N phi (p4_w P) s =
    / sqrt (INR N) *
      (dot N (fun j => w_R j - p4_w P j) (phi s) +
       gamma * dot N (p4_w P) (phi s_next))) /\
  (dot N
     (Step02_Fw_vec cw rho
        (Step02_f_eta M (p4_aux P) (psi s)) Delta (phi s)) v_w =
   cw * rho * Step02_f_eta M (p4_aux P) (psi s) * Delta *
     dot N (phi s) v_w) /\
  (dot M
     (Step02_Fpi_vec c_pi sig_pi rho Delta R_act
        (Step02_f_eta M (p4_aux P) (psi s)) (psi s)) v_pi =
   c_pi * force_pi sig_pi rho Delta R_act *
     Step02_f_eta M (p4_aux P) (psi s) * dot M (psi s) v_pi) /\
  (dot M
     (Step02_Feta_vec c_eta gamma rho i_next
        (Step02_f_eta M (p4_aux P) (psi s))
        (Step02_f_eta M (p4_aux P) (psi s_next))
        (psi s_next)) v_eta =
   c_eta * i_next * dot M (psi s_next) v_eta +
   c_eta * gamma * rho * Step02_f_eta M (p4_aux P) (psi s) *
     dot M (psi s_next) v_eta -
   c_eta * Step02_f_eta M (p4_aux P) (psi s_next) *
     dot M (psi s_next) v_eta).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma cw c_pi c_eta rho Delta R_act sig_pi i_next
         phi psi P w_R s s_next v_w v_pi v_eta HN.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi (p4_w P) w_R s s_next HN).
  - unfold Step02_Fw_vec.
    apply Step02_dot_scale_l.
  - unfold Step02_Fpi_vec.
    apply Step02_dot_scale_l.
  - unfold Step02_Feta_vec.
    rewrite Step02_dot_scale_l.
    ring.
Qed.
