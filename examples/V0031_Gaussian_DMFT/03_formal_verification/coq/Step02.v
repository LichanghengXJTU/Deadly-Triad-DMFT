From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0031_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat)
         (gamma etaw etapi etaf sb cw cpi ceta Fw Fpi Feta
          uw uW uPi uEta uLearn : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R),
    0 < INR N ->
    0 < INR M ->
    0 < sb ->
    and
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next)))
        (uw * (cw * Fw + cpi * Fpi + ceta * Feta)
           + uW * (sb * cw) + uPi * (sb * cpi) + uEta * (sb * ceta)
           + uLearn * Feta =
         uw * (((sb * cw) * Fw + (sb * cpi) * Fpi + (sb * ceta) * Feta) / sb)
           + uW * (sb * cw) + uPi * (sb * cpi) + uEta * (sb * ceta)
           + uLearn * Feta)).
Proof.
  intros N M gamma etaw etapi etaf sb cw cpi ceta Fw Fpi Feta
         uw uW uPi uEta uLearn phi w w_R s s_next Y1 Y2 t1 t2 G
         HN HM Hsb.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + field; lra.
Qed.
