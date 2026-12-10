From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0013_step02_dirac_embedding_and_td_decomp :
  and
    (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
            (G : Y1 -> Y2 -> R),
       dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1))
    (and
      (forall (N : nat) (gamma : R) (phi : nat -> Vec)
              (w w_R : Vec) (s s_next : nat),
         0 < INR N ->
         proj_V N phi w_R s + gamma * proj_V N phi w s_next -
         proj_V N phi w s =
         / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)))
      (and
        (forall (B : R) (N M : nat)
                (eta_w eta_pi eta_mu eta_f cw kw cpi cmu ceta
                 Fw Fpi Fmu Feta : R),
           0 < B -> 0 < INR N -> 0 < INR M ->
           cw = eta_w / (B * sqrt (INR N)) ->
           kw = sqrt B * cw ->
           cpi = eta_pi / (B * sqrt (INR M)) ->
           cmu = eta_mu / (B * sqrt (INR M)) ->
           ceta = eta_f / (B * sqrt (INR M)) ->
           cw * Fw + cpi * Fpi + cmu * Fmu + ceta * Feta =
           (kw / sqrt B) * Fw +
           (eta_pi / (B * sqrt (INR M))) * Fpi +
           (eta_mu / (B * sqrt (INR M))) * Fmu +
           (eta_f / (B * sqrt (INR M))) * Feta)
        (forall (M : nat)
                (sigpi eta_psis eta_psisp gamma rho Del phis Ract psis isp
                 kc ka feta fetap FwA FwB FpiA FpiB
                 FetaScalarA FetaScalarB FetaVecA FetaVecB : R),
           0 < INR M -> 0 < sigpi ->
           kc = 1 + eta_psis / sqrt (INR M) ->
           ka = 1 ->
           feta = 1 + eta_psis / sqrt (INR M) ->
           fetap = 1 + eta_psisp / sqrt (INR M) ->
           FwA = kc * rho * Del * phis ->
           FwB = (1 + eta_psis / sqrt (INR M)) * rho * Del * phis ->
           FpiA = ka * rho * Del * Ract / sigpi ^ 2 * psis ->
           FpiB = rho * Del * Ract / sigpi ^ 2 * psis ->
           FetaScalarA = isp + gamma * rho * feta - fetap ->
           FetaScalarB = isp - 1 + gamma * rho +
                          gamma * rho * (eta_psis / sqrt (INR M)) -
                          (eta_psisp / sqrt (INR M)) ->
           FetaVecA = FetaScalarA * psis ->
           FetaVecB = FetaScalarB * psis ->
           and (FwA = FwB)
             (and (FpiA = FpiB)
               (and (FetaScalarA = FetaScalarB)
                    (FetaVecA = FetaVecB)))))).
Proof.
  split.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + intros N gamma phi w w_R s s_next HN.
      exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + split.
      * intros B N M eta_w eta_pi eta_mu eta_f cw kw cpi cmu ceta
               Fw Fpi Fmu Feta HB HN HM Hcw Hkw Hcpi Hcmu Hceta.
        replace (kw / sqrt B) with cw by
          (rewrite Hkw;
           field;
           apply Rgt_not_eq;
           apply sqrt_lt_R0;
           lra).
        rewrite Hcpi.
        rewrite Hcmu.
        rewrite Hceta.
        reflexivity.
      * intros M sigpi eta_psis eta_psisp gamma rho Del phis Ract psis isp
               kc ka feta fetap FwA FwB FpiA FpiB
               FetaScalarA FetaScalarB FetaVecA FetaVecB
               HM Hsig Hkc Hka Hfeta Hfetap
               HFwA HFwB HFpiA HFpiB HFscalarA HFscalarB
               HFvecA HFvecB.
        split.
        -- rewrite HFwA.
           rewrite HFwB.
           rewrite Hkc.
           reflexivity.
        -- split.
           ++ rewrite HFpiA.
              rewrite HFpiB.
              rewrite Hka.
              field; apply Rgt_not_eq; nra.
           ++ split.
              ** rewrite HFscalarA.
                 rewrite HFscalarB.
                 rewrite Hfeta.
                 rewrite Hfetap.
                 field; apply Rgt_not_eq; apply sqrt_lt_R0; lra.
              ** rewrite HFvecA.
                 rewrite HFvecB.
                 rewrite HFscalarA.
                 rewrite HFscalarB.
                 rewrite Hfeta.
                 rewrite Hfetap.
                 field; apply Rgt_not_eq; apply sqrt_lt_R0; lra.
Qed.
