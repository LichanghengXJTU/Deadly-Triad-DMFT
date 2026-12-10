From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0002_step02_dirac_embedding_and_td_decomp :
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
          (G : Y1 -> Y2 -> R),
      dirac_eval t1
        (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) /\
  (forall (N : nat) (gamma : R) (phi : nat -> Vec)
          (w w_R : Vec) (s s_next : nat),
      0 < INR N ->
      proj_V N phi w_R s + gamma * proj_V N phi w s_next -
      proj_V N phi w s =
      / sqrt (INR N) *
      (dot N (fun j => w_R j - w j) (phi s) +
       gamma * dot N w (phi s_next))) /\
  (forall (B : R) (N M : nat)
          (etaw etapi etamu rho Delta phiw kzero Rres psi sigpi
           rhop Deltap phip : R),
      0 < B -> 0 < INR N -> 0 < INR M -> etamu = 0 ->
      etamu / (B * sqrt (INR M)) = 0 /\
      (etaw / (B * sqrt (INR N))) * B * 1 * rho * Delta * phiw +
      (etapi / (B * sqrt (INR M))) * B * kzero * rho * Delta * Rres *
        psi / sigpi ^ 2 +
      (etamu / (B * sqrt (INR M))) * B * 1 * rhop * Deltap * phip =
      (sqrt B * (etaw / (B * sqrt (INR N)))) * sqrt B * 1 * rho *
        Delta * phiw +
      (sqrt B * (etapi / (B * sqrt (INR M)))) * sqrt B * kzero * rho *
        Delta * Rres * psi / sigpi ^ 2 +
      (sqrt B * (etamu / (B * sqrt (INR M)))) * sqrt B * 1 * rhop *
        Deltap * phip).
Proof.
  split.
  - intros Y1 Y2 t1 t2 G.
    exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + intros N gamma phi w w_R s s_next HN.
      exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + intros B N M etaw etapi etamu rho Delta phiw kzero Rres psi sigpi
             rhop Deltap phip HB HN HM Hmu.
      split.
      * rewrite Hmu.
        unfold Rdiv.
        ring.
      * assert (Hw :
          forall (c B0 rho0 Delta0 phi0 : R),
            0 <= B0 ->
            c * B0 * 1 * rho0 * Delta0 * phi0 =
            (sqrt B0 * c) * sqrt B0 * 1 * rho0 * Delta0 * phi0).
        { intros c B0 rho0 Delta0 phi0 HB0.
          assert (Hs : sqrt B0 * sqrt B0 = B0)
            by (apply sqrt_sqrt; lra).
          replace ((sqrt B0 * c) * sqrt B0 * 1 * rho0 * Delta0 * phi0)
            with (c * (sqrt B0 * sqrt B0) * 1 * rho0 * Delta0 * phi0)
            by ring.
          rewrite Hs.
          ring. }
        assert (Hpi :
          forall (c B0 k rho0 Delta0 Rres0 psi0 d : R),
            0 <= B0 ->
            c * B0 * k * rho0 * Delta0 * Rres0 * psi0 / d =
            (sqrt B0 * c) * sqrt B0 * k * rho0 * Delta0 * Rres0 *
              psi0 / d).
        { intros c B0 k rho0 Delta0 Rres0 psi0 d HB0.
          assert (Hs : sqrt B0 * sqrt B0 = B0)
            by (apply sqrt_sqrt; lra).
          assert (Hnum :
            c * B0 * k * rho0 * Delta0 * Rres0 * psi0 =
            (sqrt B0 * c) * sqrt B0 * k * rho0 * Delta0 * Rres0 * psi0).
          { replace
              ((sqrt B0 * c) * sqrt B0 * k * rho0 * Delta0 * Rres0 * psi0)
              with
              (c * (sqrt B0 * sqrt B0) * k * rho0 * Delta0 * Rres0 * psi0)
              by ring.
            rewrite Hs.
            ring. }
          rewrite Hnum.
          reflexivity. }
        assert (HB0 : 0 <= B) by lra.
        rewrite (Hw (etaw / (B * sqrt (INR N))) B rho Delta phiw HB0).
        rewrite (Hpi (etapi / (B * sqrt (INR M))) B kzero rho Delta Rres
          psi (sigpi ^ 2) HB0).
        rewrite (Hw (etamu / (B * sqrt (INR M))) B rhop Deltap phip HB0).
        reflexivity.
Qed.
