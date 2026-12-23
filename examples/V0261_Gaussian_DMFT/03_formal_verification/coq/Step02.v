From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w Bbatch sN : R) : R := eta_w / (Bbatch * sN).
Definition step02_cpi (eta_pi Bbatch sM : R) : R := eta_pi / (Bbatch * sM).
Definition step02_ceta (eta_f Bbatch sM : R) : R := eta_f / (Bbatch * sM).

Theorem v0261_step02_dirac_embedding_and_td_decomp :
  forall
    (N M Bnat : nat)
    (p : Param4)
    (w_R : Vec) (phi : nat -> Vec) (s s_next : nat)
    (gamma : R)
    (target : R) (next : R -> R) (G : R -> R -> R)
    (eta_w eta_pi eta_f Bbatch ka rho Delta Ract fetaS fetaSp
       iNow sig_pi psi psiSp : R)
    (kc rho_b Delta_b ph_b : nat -> R),
    0 < INR N ->
    0 < Bbatch ->
    sig_pi <> 0 ->
    (dirac_eval target (fun x : R =>
       dirac_eval (next x) (fun y : R => G x y)) =
     G target (next target))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next -
       proj_V N phi (p4_w p) s =
     / sqrt (INR N) *
       (dot N (fun j : nat => w_R j - p4_w p j) (phi s) +
        gamma * dot N (p4_w p) (phi s_next)))
    /\
    (sumN Bnat
       (fun b : nat =>
          step02_cw eta_w Bbatch (sqrt (INR N)) *
          (kc b * rho_b b * Delta_b b * ph_b b)) =
     step02_cw eta_w Bbatch (sqrt (INR N)) *
       sumN Bnat (fun b : nat => kc b * rho_b b * Delta_b b * ph_b b))
    /\
    (step02_cpi eta_pi Bbatch (sqrt (INR M)) * ka * rho * Delta *
       Ract * psi / (sig_pi ^ 2) =
     (step02_cpi eta_pi Bbatch (sqrt (INR M)) * ka * psi) *
       force_pi sig_pi rho Delta Ract)
    /\
    (step02_ceta eta_f Bbatch (sqrt (INR M)) *
       (iNow + gamma * rho * fetaS - fetaSp) * psiSp =
     step02_ceta eta_f Bbatch (sqrt (INR M)) * iNow * psiSp +
       step02_ceta eta_f Bbatch (sqrt (INR M)) *
         gamma * rho * fetaS * psiSp -
       step02_ceta eta_f Bbatch (sqrt (INR M)) * fetaSp * psiSp)
    /\
    ((sqrt Bbatch * step02_cw eta_w Bbatch (sqrt (INR N))) *
       (sqrt Bbatch * step02_cw eta_w Bbatch (sqrt (INR N))) =
     Bbatch *
       (step02_cw eta_w Bbatch (sqrt (INR N)) *
        step02_cw eta_w Bbatch (sqrt (INR N)))).
Proof.
  intros N M Bnat p w_R phi s s_next gamma target next G
         eta_w eta_pi eta_f Bbatch ka rho Delta Ract fetaS fetaSp
         iNow sig_pi psi psiSp kc rho_b Delta_b ph_b HN HB Hsig.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (@eq06_dirac_embedding_elimination R R target next G).
  - exact (eq03_v0001_td_residual_decomp
             N gamma phi (p4_w p) w_R s s_next HN).
  - exact (sumN_scale_l Bnat (step02_cw eta_w Bbatch (sqrt (INR N)))
             (fun b : nat => kc b * rho_b b * Delta_b b * ph_b b)).
  - unfold force_pi.
    assert (Hsig_sq : sig_pi ^ 2 <> 0) by nra.
    field; repeat split; assumption.
  - ring.
  - remember (step02_cw eta_w Bbatch (sqrt (INR N))) as cw eqn:Hcw.
    set (sb := sqrt Bbatch).
    assert (Hsq : sb * sb = Bbatch) by (unfold sb; apply sqrt_sqrt; lra).
    rewrite <- Hsq.
    ring.
Qed.
