From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0006_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N Bbatch M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (etaw etapi Fw Fpi Fmu cw cpi cmu kw kpiact : R)
         (sig_pi rho Delta R_act : R),
    0 < INR N ->
    0 < INR Bbatch ->
    0 < INR M ->
    cw = etaw / (INR Bbatch * sqrt (INR N)) ->
    cpi = etapi / (INR Bbatch * sqrt (INR M)) ->
    cmu = 0 ->
    kw = sqrt (INR Bbatch) * cw ->
    kpiact = sqrt (INR Bbatch) * cpi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    /\
    (cw * INR Bbatch * Fw + cpi * INR Bbatch * Fpi + cmu * INR Bbatch * Fmu
       = kw * sqrt (INR Bbatch) * Fw + kpiact * sqrt (INR Bbatch) * Fpi)
    /\
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)).
Proof.
  intros Y1 Y2 t1 t2 G N Bbatch M gamma phi w w_R s s_next
         etaw etapi Fw Fpi Fmu cw cpi cmu kw kpiact sig_pi rho Delta R_act
         HN HB HM Hcw Hcpi Hcmu Hkw Hkpi.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
  - rewrite Hkw, Hkpi.
    set (sB := sqrt (INR Bbatch)) in *.
    assert (HsB : sB * sB = INR Bbatch) by
      (unfold sB; apply sqrt_sqrt; lra).
    rewrite Hcmu.
    rewrite <- HsB.
    ring.
  - unfold force_pi.
    reflexivity.
Qed.
