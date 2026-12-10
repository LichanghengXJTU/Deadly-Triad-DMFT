From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0007_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
    (s s_next : nat)
    (B etaw etapi etamu k0 rho Delta phis psip qmu dpi sigpi sigmu xi tau
     cw cpi cmu kw kpi kmu : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    qmu <> 0 ->
    sigpi <> 0 ->
    etamu = 0 ->
    cw = etaw / (B * sqrt (INR N)) ->
    cpi = etapi / (B * sqrt (INR M)) ->
    cmu = etamu / (B * sqrt (INR M)) ->
    kw = sqrt B * cw ->
    kpi = sqrt B * cpi ->
    kmu = sqrt B * cmu ->
    and
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
         G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
           proj_V N phi w s =
         Rinv (sqrt (INR N)) *
           (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
        (and
          (cmu = 0)
          (and
            (etamu * phis = 0)
            (sqrt B *
               (kw * (k0 * rho * Delta * phis) +
                kpi * ((dpi / qmu) * rho * Delta * (sigmu * xi - tau) /
                         (sigpi * sigpi) * psip) +
                kmu * (etamu * phis)) =
             (etaw / sqrt (INR N)) * (k0 * rho * Delta * phis) +
             (etapi / sqrt (INR M)) *
               ((dpi / qmu) * rho * Delta * (sigmu * xi - tau) /
                  (sigpi * sigpi) * psip) +
             (etamu / sqrt (INR M)) * (etamu * phis))))).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma phi w w_R s s_next
         B etaw etapi etamu k0 rho Delta phis psip qmu dpi sigpi sigmu xi tau
         cw cpi cmu kw kpi kmu
         HN HM HB Hq Hsig Hetamu Hcw Hcpi Hcmu Hkw Hkpi Hkmu.
  assert (HDirac :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
    G t1 (t2 t1)).
  { exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G). }
  assert (HTD :
    proj_V N phi w_R s + gamma * proj_V N phi w s_next -
      proj_V N phi w s =
    Rinv (sqrt (INR N)) *
      (dot N (fun j => w_R j - w j) (phi s) +
       gamma * dot N w (phi s_next))).
  { exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN). }
  assert (Hcmu0 : cmu = 0).
  { rewrite Hcmu, Hetamu. unfold Rdiv. ring. }
  assert (HmuF : etamu * phis = 0).
  { rewrite Hetamu. ring. }
  assert (HsNpos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (HsMpos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (HsBsq : sqrt B * sqrt B = B) by (apply sqrt_sqrt; lra).
  assert (Hscale : forall e D : R, 0 < B -> 0 < D ->
      sqrt B * (sqrt B * (e / (B * D))) = e / D).
  {
    intros e D HBpos HDpos.
    replace (sqrt B * (sqrt B * (e / (B * D))))
      with ((sqrt B * sqrt B) * (e / (B * D))) by ring.
    rewrite HsBsq.
    field; nra.
  }
  assert (HscW : sqrt B * kw = etaw / sqrt (INR N)).
  {
    rewrite Hkw, Hcw.
    exact (Hscale etaw (sqrt (INR N)) HB HsNpos).
  }
  assert (HscPi : sqrt B * kpi = etapi / sqrt (INR M)).
  {
    rewrite Hkpi, Hcpi.
    exact (Hscale etapi (sqrt (INR M)) HB HsMpos).
  }
  assert (HscMu : sqrt B * kmu = etamu / sqrt (INR M)).
  {
    rewrite Hkmu, Hcmu.
    exact (Hscale etamu (sqrt (INR M)) HB HsMpos).
  }
  assert (HForce :
    sqrt B *
      (kw * (k0 * rho * Delta * phis) +
       kpi * ((dpi / qmu) * rho * Delta * (sigmu * xi - tau) /
                (sigpi * sigpi) * psip) +
       kmu * (etamu * phis)) =
    (etaw / sqrt (INR N)) * (k0 * rho * Delta * phis) +
    (etapi / sqrt (INR M)) *
      ((dpi / qmu) * rho * Delta * (sigmu * xi - tau) /
         (sigpi * sigpi) * psip) +
    (etamu / sqrt (INR M)) * (etamu * phis)).
  {
    set (Fw := k0 * rho * Delta * phis).
    set (Fpi := (dpi / qmu) * rho * Delta * (sigmu * xi - tau) /
                  (sigpi * sigpi) * psip).
    set (Fmu := etamu * phis).
    change (sqrt B * (kw * Fw + kpi * Fpi + kmu * Fmu) =
            (etaw / sqrt (INR N)) * Fw +
            (etapi / sqrt (INR M)) * Fpi +
            (etamu / sqrt (INR M)) * Fmu).
    replace (sqrt B * (kw * Fw + kpi * Fpi + kmu * Fmu))
      with ((sqrt B * kw) * Fw +
            (sqrt B * kpi) * Fpi +
            (sqrt B * kmu) * Fmu) by ring.
    rewrite HscW, HscPi, HscMu.
    reflexivity.
  }
  split.
  - exact HDirac.
  - split.
    + exact HTD.
    + split.
      * exact Hcmu0.
      * split.
        -- exact HmuF.
        -- exact HForce.
Qed.
