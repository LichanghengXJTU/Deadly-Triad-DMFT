From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0008_step02_dirac_embedding_and_td_decomp :
  forall (N M : nat) (B gamma eta_w eta_pi eta_f iSp rho : R)
         (s s_next t1 : nat) (t2a : nat -> nat) (G : nat -> nat -> R)
         (w wR : Vec) (phi : nat -> Vec)
         (eta : Vec) (psi psi_next : Vec),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    and (dirac_eval t1 (fun y1 => dirac_eval (t2a y1) (fun y2 => G y1 y2)) = G t1 (t2a t1))
        (and (proj_V N phi wR s + gamma * proj_V N phi w s_next - proj_V N phi w s =
                / sqrt (INR N) * (dot N (fun j => wR j - w j) (phi s) +
                                  gamma * dot N w (phi s_next)))
             (and ((sqrt B * (eta_w / (B * sqrt (INR N)))) ^ 2 -
                     eta_w ^ 2 / (B * INR N) +
                   (sqrt B * (eta_pi / (B * sqrt (INR M)))) ^ 2 -
                     eta_pi ^ 2 / (B * INR M) +
                   (sqrt B * (eta_f / (B * sqrt (INR M)))) ^ 2 -
                     eta_f ^ 2 / (B * INR M) = 0)
                  (iSp + gamma * rho * (1 + dot M eta psi / sqrt (INR M)) -
                      (1 + dot M eta psi_next / sqrt (INR M)) =
                   (iSp + gamma * rho - 1) +
                      (1 / sqrt (INR M)) *
                        (gamma * rho * dot M eta psi - dot M eta psi_next)))).
Proof.
  intros N M B gamma eta_w eta_pi eta_f iSp rho s s_next t1 t2a G w wR phi eta psi psi_next HN HM HB.
  assert (HA : dirac_eval t1 (fun y1 => dirac_eval (t2a y1) (fun y2 => G y1 y2)) = G t1 (t2a t1)).
  { exact (@eq06_dirac_embedding_elimination nat nat t1 t2a G). }
  assert (HBtd : proj_V N phi wR s + gamma * proj_V N phi w s_next - proj_V N phi w s =
                / sqrt (INR N) * (dot N (fun j => wR j - w j) (phi s) +
                                  gamma * dot N w (phi s_next))).
  { exact (eq03_v0001_td_residual_decomp N gamma phi w wR s s_next HN). }
  assert (HC : (sqrt B * (eta_w / (B * sqrt (INR N)))) ^ 2 -
                     eta_w ^ 2 / (B * INR N) +
                   (sqrt B * (eta_pi / (B * sqrt (INR M)))) ^ 2 -
                     eta_pi ^ 2 / (B * INR M) +
                   (sqrt B * (eta_f / (B * sqrt (INR M)))) ^ 2 -
                     eta_f ^ 2 / (B * INR M) = 0).
  {
    assert (Hpair_gen : forall (x B0 X0 sB sX : R),
               sB * sB = B0 -> sX * sX = X0 -> sB <> 0 -> sX <> 0 ->
               (sB * (x / (B0 * sX))) ^ 2 = x ^ 2 / (B0 * X0)).
    {
      intros x B0 X0 sB sX HsB HsX HsBnz HsXnz.
      subst B0.
      subst X0.
      assert (HsB2nz : sB * sB <> 0) by nra.
      assert (HsX2nz : sX * sX <> 0) by nra.
      assert (Hden1nz : (sB * sB) * sX <> 0) by nra.
      assert (Hden2nz : (sB * sB) * (sX * sX) <> 0) by nra.
      field; nra.
    }
    assert (Hpair : forall (x X : R), 0 < X ->
               (sqrt B * (x / (B * sqrt X))) ^ 2 = x ^ 2 / (B * X)).
    {
      intros x X HX.
      apply (Hpair_gen x B X (sqrt B) (sqrt X)).
      - apply sqrt_sqrt. lra.
      - apply sqrt_sqrt. lra.
      - intro Hzero.
        assert (Hpos : 0 < sqrt B) by (apply sqrt_lt_R0; lra).
        rewrite Hzero in Hpos. lra.
      - intro Hzero.
        assert (Hpos : 0 < sqrt X) by (apply sqrt_lt_R0; lra).
        rewrite Hzero in Hpos. lra.
    }
    assert (Hw : (sqrt B * (eta_w / (B * sqrt (INR N)))) ^ 2 =
                 eta_w ^ 2 / (B * INR N)).
    { apply Hpair. lra. }
    assert (Hpi : (sqrt B * (eta_pi / (B * sqrt (INR M)))) ^ 2 =
                  eta_pi ^ 2 / (B * INR M)).
    { apply Hpair. lra. }
    assert (Heta : (sqrt B * (eta_f / (B * sqrt (INR M)))) ^ 2 =
                   eta_f ^ 2 / (B * INR M)).
    { apply Hpair. lra. }
    rewrite Hw, Hpi, Heta.
    ring.
  }
  assert (HD : iSp + gamma * rho * (1 + dot M eta psi / sqrt (INR M)) -
                      (1 + dot M eta psi_next / sqrt (INR M)) =
                   (iSp + gamma * rho - 1) +
                      (1 / sqrt (INR M)) *
                        (gamma * rho * dot M eta psi - dot M eta psi_next)).
  {
    set (q := dot M eta psi).
    set (p := dot M eta psi_next).
    set (sM := sqrt (INR M)).
    unfold Rdiv.
    set (invM := Rinv sM).
    ring.
  }
  exact (conj HA (conj HBtd (conj HC HD))).
Qed.
