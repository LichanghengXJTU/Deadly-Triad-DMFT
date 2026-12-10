From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0037_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma etaw etapi etaf etadotpsi rho Delta Bbatch : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    and
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
         = G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next
           - proj_V N phi w s
         = / sqrt (INR N) *
             (dot N (fun j => w_R j - w j) (phi s)
              + gamma * dot N w (phi s_next)))
        ((sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N)))) *
           ((1 + etadotpsi / sqrt (INR M)) * rho * Delta)
         + sqrt Bbatch * (etapi / (Bbatch * sqrt (INR M))
                          + etaf / (Bbatch * sqrt (INR M)))
         =
         etaw * rho * Delta / (sqrt Bbatch * sqrt (INR N))
         + etaw * etadotpsi * rho * Delta /
             (sqrt Bbatch * sqrt (INR N) * sqrt (INR M))
         + etapi / (sqrt Bbatch * sqrt (INR M))
         + etaf / (sqrt Bbatch * sqrt (INR M)))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma etaw etapi etaf etadotpsi rho Delta Bbatch
         phi w w_R s s_next HN HM HB.
  split.
  - apply eq06_dirac_embedding_elimination.
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (HpN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
      assert (HpM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
      assert (HpB : 0 < sqrt Bbatch) by (apply sqrt_lt_R0; lra).
      set (sB := sqrt Bbatch).
      assert (HsBpos : 0 < sB) by (unfold sB; exact HpB).
      assert (HsBsq : sB * sB = Bbatch).
      { unfold sB. apply sqrt_sqrt. lra. }
      replace Bbatch with (sB * sB) by exact HsBsq.
      assert (HsBnz : sB <> 0) by (apply Rgt_not_eq; exact HsBpos).
      assert (HpNnz : sqrt (INR N) <> 0) by (apply Rgt_not_eq; exact HpN).
      assert (HpMnz : sqrt (INR M) <> 0) by (apply Rgt_not_eq; exact HpM).
      field; repeat split; try assumption; try lra; try nra;
        try (apply Rgt_not_eq; nra);
        try (apply Rgt_not_eq; lra).
Qed.
