From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0016_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma : R) (phi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (B eta_w eta_pi eta_f etav rho Dval Rval iVal sigpi : R)
         (phis phisp psi psip scalar_wR scalar_w : R),
  0 < INR N ->
  0 < INR M ->
  0 < B ->
  0 < sigpi ->
  and
    (dirac_eval t1 (fun y1 : Y1 => dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2)) = G t1 (t2 t1))
    (and
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
      (and
        ((scalar_wR * phis) / sqrt (INR N) +
         gamma * (scalar_w * phisp) / sqrt (INR N) -
         (scalar_w * phis) / sqrt (INR N) =
         (((scalar_wR - scalar_w) * phis + gamma * scalar_w * phisp) / sqrt (INR N)))
        (and
          ((iVal + gamma * rho * (1 + etav * psi / sqrt (INR M)) -
            (1 + etav * psip / sqrt (INR M))) =
           ((iVal + gamma * rho - 1) +
            etav * (gamma * rho * psi - psip) / sqrt (INR M)))
          (
            ((eta_w / (B * sqrt (INR N))) *
               (B * ((1 + etav * psi / sqrt (INR M)) * rho * Dval * phis)) +
             (eta_pi / (B * sqrt (INR M))) *
               (B * ((1 + etav * psi / sqrt (INR M)) * rho * Dval * Rval * psi / sigpi ^ 2)) +
             (eta_f / (B * sqrt (INR M))) *
               (B * ((iVal + gamma * rho * (1 + etav * psi / sqrt (INR M)) -
                        (1 + etav * psip / sqrt (INR M))) * psip)))
            =
            ((eta_w / (sqrt B * sqrt (INR N))) *
               (sqrt B * ((1 + etav * psi / sqrt (INR M)) * rho * Dval * phis)) +
             (eta_pi / (sqrt B * sqrt (INR M))) *
               (sqrt B * ((1 + etav * psi / sqrt (INR M)) * rho * Dval * Rval * psi / sigpi ^ 2)) +
             (eta_f / (sqrt B * sqrt (INR M))) *
               (sqrt B * (((iVal + gamma * rho - 1) +
                          etav * (gamma * rho * psi - psip) / sqrt (INR M)) * psip)))
          )
        )
      )
    ).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         B eta_w eta_pi eta_f etav rho Dval Rval iVal sigpi
         phis phisp psi psip scalar_wR scalar_w HN HM HB Hsig.
  assert (HsN : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsB : 0 < sqrt B) by (apply sqrt_lt_R0; lra).
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + split.
      * field; nra.
      * split.
        -- field; nra.
        -- field; nra.
Qed.
