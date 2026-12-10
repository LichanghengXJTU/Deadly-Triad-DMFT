From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Lemma v0006_step02_sqrt_div_cancel :
  forall B x : R, 0 < B -> (sqrt B * x) / sqrt B = x.
Proof.
  intros B x HB.
  assert (Hpos : 0 < sqrt B) by (apply sqrt_lt_R0; lra).
  assert (Hnz : sqrt B <> 0) by (intro Hzero; rewrite Hzero in Hpos; lra).
  field; try exact Hnz; try ring; lra.
Qed.

Lemma v0006_step02_dirac_general :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R),
    dirac_eval t1
      (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
    = G t1 (t2 t1).
Proof.
  intros Y1 Y2 t1 t2 G.
  exact (eq06_dirac_embedding_elimination t1 t2 G).
Qed.

Lemma v0006_step02_td_scalar :
  forall (N : nat) (wR w phis phisp gamma : R),
    0 < INR N ->
    (wR * phis + gamma * (w * phisp) - w * phis) / sqrt (INR N) =
    (((wR - w) * phis + gamma * (w * phisp)) / sqrt (INR N)).
Proof.
  intros N wR w phis phisp gamma HN.
  replace (wR * phis + gamma * (w * phisp) - w * phis)
    with ((wR - w) * phis + gamma * (w * phisp)) by ring.
  reflexivity.
Qed.

Lemma v0006_step02_del_group :
  forall (r gamma wdotphip wdotphi : R),
    r + gamma * wdotphip - wdotphi =
    (r - wdotphi) + gamma * wdotphip.
Proof.
  intros r gamma wdotphip wdotphi.
  ring.
Qed.

Lemma v0006_step02_force_scaling :
  forall (B cw cpi cmu kw kpi kmu delExact delGrouped
          rho phiF psiF Rval q : R)
         (k0 : R -> R) (s : R),
    0 < B ->
    cmu = 0 ->
    kw = sqrt B * cw ->
    kpi = sqrt B * cpi ->
    kmu = sqrt B * cmu ->
    delExact = delGrouped ->
    (kw / sqrt B) * (k0 s) * (rho * delGrouped) * phiF
      + (kpi / sqrt B) * (k0 s) * (rho * delGrouped) * q * psiF
      + (kmu / sqrt B) * (k0 s) * (rho * delGrouped) * Rval
    =
    cw * (k0 s) * (rho * delExact) * phiF
      + cpi * (k0 s) * (rho * delExact) * q * psiF
      + cmu * (k0 s) * (rho * delExact) * Rval.
Proof.
  intros B cw cpi cmu kw kpi kmu delExact delGrouped rho phiF psiF
         Rval q k0 s HB Hcmu Hkw Hkpi Hkmu Hdel.
  assert (Hcw : kw / sqrt B = cw).
  { rewrite Hkw. apply v0006_step02_sqrt_div_cancel. exact HB. }
  assert (Hcpi : kpi / sqrt B = cpi).
  { rewrite Hkpi. apply v0006_step02_sqrt_div_cancel. exact HB. }
  assert (Hcmu0 : kmu / sqrt B = cmu).
  { rewrite Hkmu. apply v0006_step02_sqrt_div_cancel. exact HB. }
  rewrite Hcw, Hcpi, Hcmu0, Hdel, Hcmu.
  ring.
Qed.

Lemma v0006_step02_force_scaling_div :
  forall (B cw cpi cmu kw kpi kmu delExact delGrouped
          rho phiF psiF tau sigmu xi sigpi : R)
         (k0 : R -> R) (s : R),
    0 < B ->
    cmu = 0 ->
    kw = sqrt B * cw ->
    kpi = sqrt B * cpi ->
    kmu = sqrt B * cmu ->
    delExact = delGrouped ->
    (kw / sqrt B) * (k0 s) * (rho * delGrouped) * phiF
      + (kpi / sqrt B) * (k0 s) * (rho * delGrouped)
          * ((tau + sigmu * xi) / (sigpi * sigpi)) * psiF
      + (kmu / sqrt B) * (k0 s) * (rho * delGrouped)
          * (tau + sigmu * xi)
    =
    cw * (k0 s) * (rho * delExact) * phiF
      + cpi * (k0 s) * (rho * delExact)
          * ((tau + sigmu * xi) / (sigpi * sigpi)) * psiF
      + cmu * (k0 s) * (rho * delExact) * (tau + sigmu * xi).
Proof.
  intros B cw cpi cmu kw kpi kmu delExact delGrouped
         rho phiF psiF tau sigmu xi sigpi k0 s
         HB Hcmu Hkw Hkpi Hkmu Hdel.
  exact (v0006_step02_force_scaling B cw cpi cmu kw kpi kmu
           delExact delGrouped rho phiF psiF
           (tau + sigmu * xi)
           ((tau + sigmu * xi) / (sigpi * sigpi))
           k0 s HB Hcmu Hkw Hkpi Hkmu Hdel).
Qed.

Theorem v0006_step02_dirac_embedding_and_td_decomp :
  and
    (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
            (G : Y1 -> Y2 -> R),
        dirac_eval t1
          (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1))
    (and
      (forall (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
              (s s_next : nat),
          0 < INR N ->
          proj_V N phi w_R s + gamma * proj_V N phi w s_next
            - proj_V N phi w s =
          / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s)
             + gamma * dot N w (phi s_next)))
      (and
        (forall (N : nat) (wR w phis phisp gamma : R),
            0 < INR N ->
            (wR * phis + gamma * (w * phisp) - w * phis) / sqrt (INR N) =
            (((wR - w) * phis + gamma * (w * phisp)) / sqrt (INR N)))
        (and
          (forall (r gamma wdotphip wdotphi : R),
              r + gamma * wdotphip - wdotphi =
              (r - wdotphi) + gamma * wdotphip)
          (forall (B cw cpi cmu kw kpi kmu delExact delGrouped
                   rho phiF psiF tau sigmu xi sigpi : R)
                  (k0 : R -> R) (s : R),
              0 < B ->
              cmu = 0 ->
              kw = sqrt B * cw ->
              kpi = sqrt B * cpi ->
              kmu = sqrt B * cmu ->
              delExact = delGrouped ->
              (kw / sqrt B) * (k0 s) * (rho * delGrouped) * phiF
                + (kpi / sqrt B) * (k0 s) * (rho * delGrouped)
                    * ((tau + sigmu * xi) / (sigpi * sigpi)) * psiF
                + (kmu / sqrt B) * (k0 s) * (rho * delGrouped)
                    * (tau + sigmu * xi)
              =
              cw * (k0 s) * (rho * delExact) * phiF
                + cpi * (k0 s) * (rho * delExact)
                    * ((tau + sigmu * xi) / (sigpi * sigpi)) * psiF
                + cmu * (k0 s) * (rho * delExact) * (tau + sigmu * xi))))).
Proof.
  split.
  - exact v0006_step02_dirac_general.
  - split.
    + exact eq03_v0001_td_residual_decomp.
    + split.
      * exact v0006_step02_td_scalar.
      * split; [ exact v0006_step02_del_group
               | exact v0006_step02_force_scaling_div ].
Qed.
