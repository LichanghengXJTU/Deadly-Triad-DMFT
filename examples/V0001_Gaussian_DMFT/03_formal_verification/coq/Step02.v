From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step02_cw (eta_w : R) (B N : nat) : R :=
  eta_w / (INR B * sqrt (INR N)).

Definition step02_cpi (eta_pi : R) (B M : nat) : R :=
  eta_pi / (INR B * sqrt (INR M)).

Definition step02_kw (eta_w : R) (B N : nat) : R :=
  sqrt (INR B) * step02_cw eta_w B N.

Definition step02_Fw (rho Delta : R) (phi : nat -> Vec) (s : nat) : Vec :=
  fun j => rho * Delta * phi s j.

Definition step02_Fpi (sig_pi rho Delta R_act : R)
                     (psi : nat -> Vec) (s : nat) : Vec :=
  fun j => force_pi sig_pi rho Delta R_act * psi s j.

Lemma step02_kw_div_sqrt_eq_cw :
  forall (eta_w : R) (B N : nat),
    0 < INR B ->
    0 < INR N ->
    step02_kw eta_w B N / sqrt (INR B) = step02_cw eta_w B N.
Proof.
  intros eta_w B N HB HN.
  unfold step02_kw, step02_cw.
  assert (HB_nz : INR B <> 0). { apply Rgt_not_eq; exact HB. }
  assert (HN_nz : INR N <> 0). { apply Rgt_not_eq; exact HN. }
  assert (HBs_pos : 0 < sqrt (INR B)). { apply sqrt_lt_R0; exact HB. }
  assert (HNs_pos : 0 < sqrt (INR N)). { apply sqrt_lt_R0; exact HN. }
  assert (HBs_nz : sqrt (INR B) <> 0). { apply Rgt_not_eq; exact HBs_pos. }
  assert (HNs_nz : sqrt (INR N) <> 0). { apply Rgt_not_eq; exact HNs_pos. }
  assert (HBN_pos : 0 < INR B * sqrt (INR N)).
  { apply Rmult_lt_0_compat; [exact HB | exact HNs_pos]. }
  assert (HBN_nz : INR B * sqrt (INR N) <> 0).
  { apply Rgt_not_eq; exact HBN_pos. }
  field; repeat split; assumption.
Qed.

Theorem v0001_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat)
         (gamma eta_w eta_pi sig_pi : R)
         (phi psi : nat -> Vec)
         (w w_R uw upi : Vec)
         (s s_next : nat)
         (rho Delta R_act : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    (dirac_eval t1
       (fun y1 : Y1 =>
          dirac_eval (t2 y1) (fun y2 : Y2 => G y1 y2))
       = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next
       - proj_V N phi w s
       = / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next))) /\
    (dot N uw
       (fun j =>
          (step02_kw eta_w B N / sqrt (INR B))
            * step02_Fw rho Delta phi s j)
       + dot M upi
           (fun k =>
              step02_cpi eta_pi B M
                * step02_Fpi sig_pi rho Delta R_act psi s k)
     = dot N uw
         (fun j =>
            step02_cw eta_w B N * (rho * Delta * phi s j))
       + dot M upi
           (fun k =>
              step02_cpi eta_pi B M
                * (force_pi sig_pi rho Delta R_act * psi s k))).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi sig_pi
         phi psi w w_R uw upi s s_next rho Delta R_act HN HM HB.
  split.
  - exact (@eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G).
  - split.
    + exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN).
    + assert (H_w :
        dot N uw
          (fun j =>
             (step02_kw eta_w B N / sqrt (INR B))
               * step02_Fw rho Delta phi s j)
        = dot N uw
            (fun j =>
               step02_cw eta_w B N * (rho * Delta * phi s j))).
      { unfold dot.
        apply sumN_ext.
        intros j Hj.
        unfold step02_Fw.
        rewrite (step02_kw_div_sqrt_eq_cw eta_w B N HB HN).
        reflexivity. }
      assert (H_pi :
        dot M upi
          (fun k =>
             step02_cpi eta_pi B M
               * step02_Fpi sig_pi rho Delta R_act psi s k)
        = dot M upi
            (fun k =>
               step02_cpi eta_pi B M
                 * (force_pi sig_pi rho Delta R_act * psi s k))).
      { unfold dot.
        apply sumN_ext.
        intros k Hk.
        unfold step02_Fpi.
        reflexivity. }
      rewrite H_w, H_pi.
      reflexivity.
Qed.
