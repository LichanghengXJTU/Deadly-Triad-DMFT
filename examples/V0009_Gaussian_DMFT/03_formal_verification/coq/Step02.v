From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0009_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N B M : nat) (gamma eta_w eta_pi eta_mu sigma_pi ka : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (fstar rho Delta phi_s rvals psi_s : nat -> R),
    0 < INR N ->
    eta_mu = 0 ->
    ka = 1 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
       = G t1 (t2 t1)) /\
    ((proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      / sqrt (INR N) *
        (dot N (fun j => w_R j - w j) (phi s) +
         gamma * dot N w (phi s_next))) /\
     ((sumN B
        (fun b =>
           (eta_w / (INR B * sqrt (INR N))) *
           (fstar b * rho b * Delta b * phi_s b)) =
       (eta_w / (INR B * sqrt (INR N))) *
         sumN B (fun b => fstar b * rho b * Delta b * phi_s b)) /\
      ((sumN B
         (fun b =>
            (eta_pi / (INR B * sqrt (INR M))) *
            (ka * rho b * Delta b * (rvals b / sigma_pi ^ 2) * psi_s b)) =
        (eta_pi / (INR B * sqrt (INR M))) *
          sumN B
            (fun b =>
               rho b * Delta b * (rvals b / sigma_pi ^ 2) * psi_s b)) /\
       (eta_mu *
          ((1 / (INR B * sqrt (INR N))) *
           sumN B (fun b => rho b * Delta b)) = 0)))).
Proof.
  intros Y1 Y2 t1 t2 G N B M gamma eta_w eta_pi eta_mu sigma_pi ka
         phi w w_R s s_next fstar rho Delta phi_s rvals psi_s
         Hpos Hetamu Hka.
  split.
  - exact (eq06_dirac_embedding_elimination t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next Hpos).
    + split.
      * rewrite sumN_scale_l.
        reflexivity.
      * split.
        -- rewrite sumN_scale_l.
           rewrite Hka.
           f_equal.
           apply sumN_ext.
           intros i Hi.
           ring.
        -- rewrite Hetamu.
           ring.
Qed.
