From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0023_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (B eta_w eta_pi eta_mu : R)
         (kzero rhon DeltaMult DeltaLearn phis psis Fmu Ract sigpi : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sigpi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      Rinv (sqrt (INR N)) *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((eta_w / (B * sqrt (INR N))) *
       (kzero * rhon * (DeltaMult + DeltaLearn) * phis)
     + (eta_pi / (B * sqrt (INR M))) *
       (kzero * rhon * (DeltaMult + DeltaLearn) * (Ract / (sigpi ^ 2)) * psis)
     + (eta_mu / (B * sqrt (INR M))) * Fmu =
     ((sqrt B * (eta_w / (B * sqrt (INR N)))) / sqrt B) *
       (kzero * rhon * DeltaMult * phis + kzero * rhon * DeltaLearn * phis)
     + ((sqrt B * (eta_pi / (B * sqrt (INR M)))) / sqrt B) *
       (kzero * rhon * DeltaMult * (Ract / (sigpi ^ 2)) * psis +
        kzero * rhon * DeltaLearn * (Ract / (sigpi ^ 2)) * psis)
     + ((sqrt B * (eta_mu / (B * sqrt (INR M)))) / sqrt B) * Fmu).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next B eta_w eta_pi eta_mu
         kzero rhon DeltaMult DeltaLearn phis psis Fmu Ract sigpi
         HN HM HB Hs.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (HspN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
      assert (HspM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
      assert (HspB : 0 < sqrt B) by (apply sqrt_lt_R0; lra).
      assert (Hsig2 : 0 < sigpi ^ 2) by nra.
      field; nra.
Qed.
