From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0039_step02_dirac_embedding_and_td_decomp :
  forall (N M B : nat)
         (gamma etaw etapi etamu etaf etan istep rho psis psisp
          Fw Fpi Fmu Feta : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    and
      (dirac_eval s
         (fun y1 => dirac_eval (phi s y1) (fun y2 => w y1 * y2)) =
       w s * phi s s)
      (and
         (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
            proj_V N phi w s =
          / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next)))
         (and
            (istep + gamma * rho * (1 + etan * psis / sqrt (INR M)) -
               (1 + etan * psisp / sqrt (INR M)) =
             (istep - 1) + gamma * rho * (1 + etan * psis / sqrt (INR M)) -
               etan * psisp / sqrt (INR M))
            (((sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) *
                sqrt (INR B) * Fw +
              (etapi / (INR B * sqrt (INR M))) * INR B * Fpi +
              (etamu / (INR B * sqrt (INR M))) * INR B * Fmu +
              (etaf / (INR B * sqrt (INR M))) * INR B * Feta) =
             (etaw / sqrt (INR N)) * Fw +
             (etapi / sqrt (INR M)) * Fpi +
             (etamu / sqrt (INR M)) * Fmu +
             (etaf / sqrt (INR M)) * Feta))).
Proof.
  intros N M B gamma etaw etapi etamu etaf etan istep rho psis psisp
         Fw Fpi Fmu Feta phi w w_R s s_next HN HM HB.
  apply conj.
  - exact (eq06_dirac_embedding_elimination s
             (fun y1 : nat => phi s y1)
             (fun (y1 : nat) (y2 : R) => w y1 * y2)).
  - apply conj.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + apply conj.
      * assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
        field; try (apply Rgt_not_eq; lra); ring.
      * assert (HsN_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
        assert (HsM_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
        assert (HsB_pos : 0 < sqrt (INR B)) by (apply sqrt_lt_R0; lra).
        assert (HBsq : sqrt (INR B) * sqrt (INR B) = INR B)
          by (apply sqrt_sqrt; lra).
        assert (Hterm1 :
          (sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) *
            sqrt (INR B) * Fw =
          (etaw / sqrt (INR N)) * Fw).
        { replace (INR B * sqrt (INR N)) with
              ((sqrt (INR B) * sqrt (INR B)) * sqrt (INR N))
            by (rewrite HBsq; reflexivity).
          field; try (apply Rgt_not_eq; nra); lra. }
        assert (Hterm2 :
          (etapi / (INR B * sqrt (INR M))) * INR B * Fpi =
          (etapi / sqrt (INR M)) * Fpi).
        { field; try (apply Rgt_not_eq; nra); lra. }
        assert (Hterm3 :
          (etamu / (INR B * sqrt (INR M))) * INR B * Fmu =
          (etamu / sqrt (INR M)) * Fmu).
        { field; try (apply Rgt_not_eq; nra); lra. }
        assert (Hterm4 :
          (etaf / (INR B * sqrt (INR M))) * INR B * Feta =
          (etaf / sqrt (INR M)) * Feta).
        { field; try (apply Rgt_not_eq; nra); lra. }
        rewrite Hterm1.
        rewrite Hterm2.
        rewrite Hterm3.
        rewrite Hterm4.
        reflexivity.
Qed.
