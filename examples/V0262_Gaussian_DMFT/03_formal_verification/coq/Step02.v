From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0262_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma etaw etapi etaf sig_pi rho Delta R_act k_a f_eta f_next i_plus : R)
         (phi : nat -> Vec) (psi psi_next w w_R : Vec)
         (X : Param4) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\
    (((etaw / (INR B * sqrt (INR N))) *
       (etaw / (INR B * sqrt (INR N))) *
       INR B * INR B * INR N) = etaw ^ 2)
    /\
    (((etapi / (INR B * sqrt (INR M))) *
       k_a * force_pi sig_pi rho Delta R_act *
       dot M (p4_pi X) psi) * sig_pi ^ 2
      =
      etapi * k_a * rho * Delta * R_act *
       dot M (p4_pi X) psi / (INR B * sqrt (INR M)))
    /\
    ((etaf / (INR B * sqrt (INR M))) *
       (i_plus + gamma * rho * f_eta - f_next) *
       dot M (p4_aux X) psi_next
      =
      etaf * (i_plus + gamma * rho * f_eta - f_next) *
       dot M (p4_aux X) psi_next / (INR B * sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma etaw etapi etaf sig_pi rho Delta R_act k_a f_eta f_next i_plus phi psi psi_next w w_R X s s_next HN HM HB Hsig.
  assert (HBnz : INR B <> 0) by (apply Rgt_not_eq; exact HB).
  assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HsMpos).
  assert (HBsMnz : INR B * sqrt (INR M) <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsMpos]).
  assert (Hsig2nz : sig_pi ^ 2 <> 0) by (intro H; apply Hsig; nra).
  repeat match goal with |- _ /\ _ => split end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - set (sN := sqrt (INR N)).
    assert (HsNpos : 0 < sN) by (unfold sN; apply sqrt_lt_R0; lra).
    assert (HsNnz : sN <> 0) by (apply Rgt_not_eq; exact HsNpos).
    assert (HBsNnz : INR B * sN <> 0) by (apply Rgt_not_eq; apply Rmult_lt_0_compat; [exact HB | exact HsNpos]).
    assert (HsNsq : sN * sN = INR N) by (unfold sN; apply sqrt_sqrt; lra).
    rewrite <- HsNsq.
    field; repeat split; assumption.
  - unfold force_pi.
    field; repeat split; assumption.
  - field; repeat split; assumption.
Qed.
