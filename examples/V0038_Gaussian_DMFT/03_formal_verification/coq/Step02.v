From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0038_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N B Mdim : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (kw c_w c_eta rho Delta phiS psiNext
          etav psiState i fnext e : R),
    0 < INR N ->
    e = etav * psiState / sqrt (INR Mdim) ->
    kw = sqrt (INR B) * c_w ->
    and
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
           / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
        (kw * rho * Delta * phiS
          + sqrt (INR B) * c_w * rho * Delta * phiS * e
          + sqrt (INR B) * c_eta * (i + gamma * rho * (1 + e) - fnext) * psiNext
         =
         sqrt (INR B) * c_w * rho * Delta * phiS * (1 + e)
          + (sqrt (INR B) * c_eta * (i - fnext) * psiNext
             + sqrt (INR B) * c_eta * gamma * rho * (1 + e) * psiNext))).
Proof.
  intros Y1 Y2 t1 t2 G N B Mdim gamma phi w w_R s s_next
         kw c_w c_eta rho Delta phiS psiNext etav psiState i fnext e
         HN He Hkw.
  split.
  - apply eq06_dirac_embedding_elimination.
  - split.
    + apply eq03_v0001_td_residual_decomp.
      exact HN.
    + rewrite Hkw.
      ring.
Qed.
