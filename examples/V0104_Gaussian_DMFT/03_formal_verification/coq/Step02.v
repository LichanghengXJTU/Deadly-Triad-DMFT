From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0104_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma Bbatch etaw etap etaf sig_pi rho Delta Ract
          c_w c_pi c_eta k_w kc feta fetaNext iS : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (psi : Vec) (P : Param4),
    0 < INR N ->
    0 < Bbatch ->
    sig_pi <> 0 ->
    c_w = etaw / (Bbatch * sqrt (INR N)) ->
    c_pi = etap / (Bbatch * sqrt (INR M)) ->
    c_eta = etaf / (Bbatch * sqrt (INR M)) ->
    k_w = sqrt Bbatch * c_w ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (c_w * Bbatch * kc * rho * Delta * dot N (p4_w P) (phi s) =
       k_w * sqrt Bbatch * kc * rho * Delta * dot N (p4_w P) (phi s)) /\
    (c_pi * Bbatch * kc * force_pi sig_pi rho Delta Ract * dot M (p4_pi P) psi =
       c_pi * Bbatch * kc * rho * Delta * Ract *
       (dot M (p4_pi P) psi / sig_pi ^ 2)) /\
    (c_eta * Bbatch * (iS + gamma * rho * feta - fetaNext) *
         dot M (p4_aux P) psi =
       c_eta * Bbatch * iS * dot M (p4_aux P) psi
       + c_eta * Bbatch * gamma * rho * feta * dot M (p4_aux P) psi
       - c_eta * Bbatch * fetaNext * dot M (p4_aux P) psi).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma Bbatch etaw etap etaf sig_pi rho Delta Ract
         c_w c_pi c_eta k_w kc feta fetaNext iS phi w w_R s s_next psi P
         HN HB Hsig Hcw Hcpi Hceta Hkw.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hkw.
    assert (HBle : 0 <= Bbatch) by lra.
    assert (HsB : sqrt Bbatch * sqrt Bbatch = Bbatch)
      by (apply sqrt_sqrt; exact HBle).
    replace (sqrt Bbatch * c_w * sqrt Bbatch)
      with (c_w * (sqrt Bbatch * sqrt Bbatch)) by ring.
    rewrite HsB.
    ring.
  - assert (Hsq_nz : sig_pi ^ 2 <> 0).
    { intro H0.
      replace (sig_pi ^ 2) with (sig_pi * sig_pi) in H0 by ring.
      apply Rmult_integral in H0.
      destruct H0 as [H0 | H0]; apply Hsig; exact H0. }
    unfold force_pi.
    field; repeat split; try lra; try nra; try exact Hsq_nz.
  - ring.
Qed.
