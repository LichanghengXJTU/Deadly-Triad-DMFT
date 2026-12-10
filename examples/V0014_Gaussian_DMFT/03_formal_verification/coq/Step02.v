From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0014_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (cw cpi cmu ceta kw kpi : R)
         (Gsumw GsumPi GsumMu iS rho fetaS fetaSp psiSp edotS edotSp : R)
         (eta_w eta_pi eta_mu eta_f : R),
    0 < INR N ->
    0 < INR B ->
    0 < INR M ->
    eta_mu = 0 ->
    cw = eta_w / (INR B * sqrt (INR N)) ->
    cpi = eta_pi / (INR B * sqrt (INR M)) ->
    cmu = eta_mu / (INR B * sqrt (INR M)) ->
    ceta = eta_f / (INR B * sqrt (INR M)) ->
    kw = sqrt (INR B) * cw ->
    kpi = sqrt (INR B) * cpi ->
    fetaS = 1 + edotS / sqrt (INR M) ->
    fetaSp = 1 + edotSp / sqrt (INR M) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       Rinv (sqrt (INR N)) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (cw * Gsumw + cpi * GsumPi + cmu * GsumMu +
       ceta * (iS + gamma * rho * fetaS - fetaSp) * psiSp =
     (kw / sqrt (INR B)) * Gsumw + (kpi / sqrt (INR B)) * GsumPi + 0 +
       ceta * ((iS + gamma * rho - 1) +
            gamma * rho * (edotS / sqrt (INR M)) -
            edotSp / sqrt (INR M)) * psiSp).
Proof.
  intros N M B gamma phi w w_R s s_next Y1 Y2 t1 t2 G
         cw cpi cmu ceta kw kpi
         Gsumw GsumPi GsumMu iS rho fetaS fetaSp psiSp edotS edotSp
         eta_w eta_pi eta_mu eta_f
         HN HB HM Hetamu Hcw Hcpi Hcmu Hceta Hkw Hkpi HfetaS HfetaSp.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (HsqrtBpos : 0 < sqrt (INR B)).
      { apply sqrt_lt_R0. lra. }
      assert (HsqrtBneq : sqrt (INR B) <> 0).
      { intro Hzero. rewrite Hzero in HsqrtBpos. lra. }
      assert (HinvB : sqrt (INR B) * Rinv (sqrt (INR B)) = 1).
      { apply Rinv_r. exact HsqrtBneq. }
      assert (Hkw_div : kw / sqrt (INR B) = cw).
      { rewrite Hkw. unfold Rdiv.
        replace (sqrt (INR B) * cw * Rinv (sqrt (INR B)))
          with (cw * (sqrt (INR B) * Rinv (sqrt (INR B)))) by ring.
        rewrite HinvB. ring. }
      assert (Hkpi_div : kpi / sqrt (INR B) = cpi).
      { rewrite Hkpi. unfold Rdiv.
        replace (sqrt (INR B) * cpi * Rinv (sqrt (INR B)))
          with (cpi * (sqrt (INR B) * Rinv (sqrt (INR B)))) by ring.
        rewrite HinvB. ring. }
      assert (Hcmu0 : cmu = 0).
      { rewrite Hcmu, Hetamu. unfold Rdiv. ring. }
      rewrite Hkw_div, Hkpi_div, Hcmu0.
      rewrite HfetaS, HfetaSp.
      ring.
Qed.
