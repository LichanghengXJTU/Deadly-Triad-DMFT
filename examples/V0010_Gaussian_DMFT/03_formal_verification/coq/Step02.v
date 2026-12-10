From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0010_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (B : nat)
         (cw cpi cmu kw kpi kmu Fw1 Fw2 Fpi Fmu : R),
    0 < INR N ->
    0 < INR B ->
    kw = sqrt (INR B) * cw ->
    kpi = sqrt (INR B) * cpi ->
    kmu = sqrt (INR B) * cmu ->
    and
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
         G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
           proj_V N phi w s =
         / sqrt (INR N) *
           (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
        (cw * (Fw1 + Fw2) + cpi * Fpi + cmu * Fmu =
         kw * (Fw1 + Fw2) / sqrt (INR B) +
         kpi * Fpi / sqrt (INR B) +
         kmu * Fmu / sqrt (INR B))).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next B
         cw cpi cmu kw kpi kmu Fw1 Fw2 Fpi Fmu HN HB Hkw Hkpi Hkmu.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + rewrite Hkw, Hkpi, Hkmu.
      assert (Hsb_pos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
      field; lra.
Qed.
