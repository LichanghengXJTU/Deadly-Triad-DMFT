From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step02_dot_force_decomp :
  forall (D B : nat) (base : Vec) (c : R) (Fb : nat -> Vec) (v : Vec),
    dot D (fun i => base i + c * sumN B (fun b => Fb b i)) v =
    dot D base v + c * sumN B (fun b => dot D (fun i => Fb b i) v).
Proof.
  intros D B base c Fb v.
  unfold dot.
  assert (Hpoint : forall i,
      (base i + c * sumN B (fun b => Fb b i)) * v i =
      base i * v i + c * sumN B (fun b => Fb b i * v i)).
  { intros i.
    rewrite (sumN_scale_r B (v i) (fun b => Fb b i)).
    ring. }
  assert (Hsum :
      sumN D (fun i => (base i + c * sumN B (fun b => Fb b i)) * v i) =
      sumN D (fun i => base i * v i + c * sumN B (fun b => Fb b i * v i))).
  { apply sumN_ext. intros i Hi. apply Hpoint. }
  rewrite Hsum.
  rewrite sumN_plus.
  rewrite !sumN_scale_l.
  rewrite (sumN_comm D B (fun i b => Fb b i * v i)).
  reflexivity.
Qed.

Lemma step02_dot_affine :
  forall (D : nat) (a b : R) (u v z : Vec),
    dot D (fun i => a * u i + b * v i) z =
    a * dot D u z + b * dot D v z.
Proof.
  intros D a b u v z.
  unfold dot.
  assert (Hsum :
      sumN D (fun i => (a * u i + b * v i) * z i) =
      sumN D (fun i => a * (u i * z i) + b * (v i * z i))).
  { apply sumN_ext. intros i Hi. ring. }
  rewrite Hsum.
  rewrite sumN_plus.
  rewrite !sumN_scale_l.
  reflexivity.
Qed.

Theorem v0200_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma eta_w eta_pi eta_mu lambda : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (a3 : Param3) (sig_pi : R)
         (rho_b Delta_b k0_b R_b : nat -> R) (s_b : nat -> nat) (s_pi : nat),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (dot N (fun i => p_w a3 i +
        (eta_w / (INR B * sqrt (INR N))) *
          sumN B (fun b => rho_b b * Delta_b b * phi (s_b b) i)) (phi s)
      = dot N (p_w a3) (phi s) +
        (eta_w / (INR B * sqrt (INR N))) *
          sumN B (fun b =>
            dot N (fun i => rho_b b * Delta_b b * phi (s_b b) i) (phi s))) /\
    (dot M (fun i =>
        (1 - eta_pi * lambda) * p_pi a3 i +
        (eta_pi * lambda) * p_mu a3 i +
        (eta_pi / (INR B * sqrt (INR M))) *
          sumN B (fun b =>
            k0_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) *
              psi (s_b b) i)) (psi s_pi)
      = dot M (fun i =>
          (1 - eta_pi * lambda) * p_pi a3 i +
          (eta_pi * lambda) * p_mu a3 i) (psi s_pi) +
        (eta_pi / (INR B * sqrt (INR M))) *
          sumN B (fun b =>
            dot M (fun i =>
              k0_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) *
                psi (s_b b) i) (psi s_pi))) /\
    (dot M (fun i => (1 - eta_mu) * p_mu a3 i + eta_mu * p_pi a3 i) (psi s_pi)
      = (1 - eta_mu) * dot M (p_mu a3) (psi s_pi) +
        eta_mu * dot M (p_pi a3) (psi s_pi)).
Proof.
  intros Y1 Y2 t1 t2 G N M B gamma eta_w eta_pi eta_mu lambda
         phi psi w w_R s s_next a3 sig_pi rho_b Delta_b k0_b R_b s_b s_pi HN.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq06_dirac_embedding_elimination.
  - apply eq03_v0001_td_residual_decomp; exact HN.
  - apply step02_dot_force_decomp.
  - apply step02_dot_force_decomp.
  - apply step02_dot_affine.
Qed.
