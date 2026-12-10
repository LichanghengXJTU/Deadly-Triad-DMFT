From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0015_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N B M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat) (eta_w eta_pi eta_f c_w c_pi c_eta c_mu : R)
         (feta fetaNext eta_dot_psi eta_next_dot_psi_next : R)
         (iField rho Delta Ract fstar phi_scalar psi_scalar psi_next_scalar : R),
    0 < INR N ->
    0 < INR B ->
    0 < INR M ->
    c_w = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_eta = eta_f / (INR B * sqrt (INR M)) ->
    c_mu = 0 ->
    feta = 1 + eta_dot_psi / sqrt (INR M) ->
    fetaNext = 1 + eta_next_dot_psi_next / sqrt (INR M) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\ 
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       Rinv (sqrt (INR N)) *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\ 
    c_w = eta_w / (INR B * sqrt (INR N)) /\ 
    c_pi = eta_pi / (INR B * sqrt (INR M)) /\ 
    c_eta = eta_f / (INR B * sqrt (INR M)) /\ 
    c_mu = 0 /\ 
    (((sqrt (INR B) * c_w) * feta * rho * Delta * phi_scalar) / sqrt (INR B)
       = c_w * feta * rho * Delta * phi_scalar) /\ 
    (((sqrt (INR B) * c_pi) * fstar * rho * Delta * Ract * psi_scalar) / sqrt (INR B)
       = c_pi * fstar * rho * Delta * Ract * psi_scalar) /\ 
    (((sqrt (INR B) * c_eta) *
        (iField + gamma * rho * feta - fetaNext) * psi_next_scalar) / sqrt (INR B)
       = c_eta * (iField + gamma * rho * feta - fetaNext) * psi_next_scalar) /\ 
    c_mu * (fstar * rho * Delta * Ract * psi_scalar) = 0 /\ 
    (iField + gamma * rho * feta - fetaNext =
       (iField - 1 - eta_next_dot_psi_next / sqrt (INR M))
         + gamma * rho + gamma * rho * (eta_dot_psi / sqrt (INR M))).
Proof.
  intros Y1 Y2 t1 t2 G N B M gamma phi w w_R s s_next
         eta_w eta_pi eta_f c_w c_pi c_eta c_mu
         feta fetaNext eta_dot_psi eta_next_dot_psi_next
         iField rho Delta Ract fstar phi_scalar psi_scalar psi_next_scalar
         HposN HposB HposM Hcw Hcpi Hceta Hcmu Hfeta HfetaNext.
  assert (Hsb_ne : sqrt (INR B) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HposB. }
  assert (Hsm_ne : sqrt (INR M) <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. exact HposM. }
  split.
  { exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G). }
  split.
  { exact (@eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HposN). }
  split.
  { exact Hcw. }
  split.
  { exact Hcpi. }
  split.
  { exact Hceta. }
  split.
  { exact Hcmu. }
  split.
  { field; lra. }
  split.
  { field; lra. }
  split.
  { field; lra. }
  split.
  { rewrite Hcmu. ring. }
  { rewrite Hfeta. rewrite HfetaNext. field; lra. }
Qed.
