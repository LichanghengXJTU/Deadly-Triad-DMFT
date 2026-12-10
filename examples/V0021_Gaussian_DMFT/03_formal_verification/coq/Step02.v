From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0021_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma : R) (phi : nat -> Vec) (w w_ref : Vec) (s s_next : nat)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (wR phis wn phisp : R)
         (rho delt rrew ii etadotps etadotpsp psinext : R)
         (etaw etapi etaf : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_ref s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_ref j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    ((wR * phis) / sqrt (INR N) +
       gamma * ((wn * phisp) / sqrt (INR N)) -
       (wn * phis) / sqrt (INR N) =
     ((wR - wn) * phis + gamma * wn * phisp) / sqrt (INR N)) /\
    (ii + gamma * rho * (1 + etadotps / sqrt (INR M)) -
       (1 + etadotpsp / sqrt (INR M)) =
     ii - 1 + gamma * rho +
       (gamma * rho * etadotps - etadotpsp) / sqrt (INR M)) /\
    ((etaw / (INR B * sqrt (INR N))) * (rho * delt * phis) +
     (etapi / (INR B * sqrt (INR M))) *
       ((1 + etadotps / sqrt (INR M)) * rho * delt * rrew * phisp) +
     (etaf / (INR B * sqrt (INR M))) *
       (ii + gamma * rho * (1 + etadotps / sqrt (INR M)) -
        (1 + etadotpsp / sqrt (INR M))) * psinext =
     ((sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) / sqrt (INR B)) *
       (rho * delt * phis) +
     ((sqrt (INR B) * (etapi / (INR B * sqrt (INR M)))) / sqrt (INR B)) *
       ((1 + etadotps / sqrt (INR M)) * rho * delt * rrew * phisp) +
     ((sqrt (INR B) * (etaf / (INR B * sqrt (INR M)))) / sqrt (INR B)) *
       (ii - 1 + gamma * rho +
        (gamma * rho * etadotps - etadotpsp) / sqrt (INR M)) * psinext).
Proof.
  intros N M B gamma phi w w_ref s s_next Y1 Y2 t1 t2 G
         wR phis wn phisp rho delt rrew ii etadotps etadotpsp psinext
         etaw etapi etaf hN hM hB.
  assert (HsNpos : 0 < sqrt (INR N)).
  { apply sqrt_lt_R0. lra. }
  assert (HsNneq : sqrt (INR N) <> 0).
  { intro H. rewrite H in HsNpos. lra. }
  assert (HsMpos : 0 < sqrt (INR M)).
  { apply sqrt_lt_R0. lra. }
  assert (HsMneq : sqrt (INR M) <> 0).
  { intro H. rewrite H in HsMpos. lra. }
  assert (HsBpos : 0 < sqrt (INR B)).
  { apply sqrt_lt_R0. lra. }
  assert (HsBneq : sqrt (INR B) <> 0).
  { intro H. rewrite H in HsBpos. lra. }
  assert (HscaleB : forall x : R,
             (sqrt (INR B) * x) / sqrt (INR B) = x).
  { intro x. field; try exact HsBneq; ring. }
  assert (Heta :
             ii + gamma * rho * (1 + etadotps / sqrt (INR M)) -
               (1 + etadotpsp / sqrt (INR M)) =
             ii - 1 + gamma * rho +
               (gamma * rho * etadotps - etadotpsp) / sqrt (INR M)).
  { field; try exact HsMneq; ring. }
  split.
  { apply eq06_dirac_embedding_elimination. }
  split.
  { exact (eq03_v0001_td_residual_decomp N gamma phi w w_ref s s_next hN). }
  split.
  { field; try exact HsNneq; ring. }
  split.
  { exact Heta. }
  { rewrite Heta. repeat rewrite HscaleB. ring. }
Qed.
