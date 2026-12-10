From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0029_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (Bbatch cw cpi kw kpi fstar fbase fdelta
          rho_w Deltab_w phis rho_pi Deltab_pi Rres sigpi2 psis : R),
    0 < INR N ->
    0 < Bbatch ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
       proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                         gamma * dot N w (phi s_next))) /\
    (fstar = fbase + fdelta ->
     kw = sqrt Bbatch * cw ->
     kpi = sqrt Bbatch * cpi ->
     (cw * (fstar * rho_w * Deltab_w * phis) +
        cpi * (fstar * rho_pi * Deltab_pi * (Rres / sigpi2) * psis) =
      (kw / sqrt Bbatch) * ((fbase + fdelta) * rho_w * Deltab_w * phis) +
        (kpi / sqrt Bbatch) *
          ((fbase + fdelta) * rho_pi * Deltab_pi * (Rres / sigpi2) * psis)) /\
     ((kw - sqrt Bbatch * cw) + (kpi - sqrt Bbatch * cpi) = 0)).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         Bbatch cw cpi kw kpi fstar fbase fdelta
         rho_w Deltab_w phis rho_pi Deltab_pi Rres sigpi2 psis HN HB.
  split.
  - apply eq06_dirac_embedding_elimination.
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + intros Hf Hkw Hkpi.
      split.
      * assert (Hsb : sqrt Bbatch <> 0).
        { apply Rgt_not_eq. apply sqrt_lt_R0. exact HB. }
        assert (Hkw' : kw / sqrt Bbatch = cw).
        { rewrite Hkw. field. exact Hsb. }
        assert (Hkpi' : kpi / sqrt Bbatch = cpi).
        { rewrite Hkpi. field. exact Hsb. }
        rewrite Hkw', Hkpi', Hf.
        reflexivity.
      * rewrite Hkw, Hkpi.
        ring.
Qed.
