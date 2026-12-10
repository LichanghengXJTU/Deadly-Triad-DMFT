From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0012_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (gamma B : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f eps_pi eps_eta : R)
         (c_w c_pi c_mu c_eta kw k_pi K K_mu K_eta : R)
         (f_eta F_mu F_eta : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    c_w = eta_w / (B * sqrt (INR N)) ->
    kw = eta_w / (sqrt B * sqrt (INR N)) ->
    c_pi = eta_pi / (B * sqrt (INR M)) ->
    c_eta = eta_f / (B * sqrt (INR M)) ->
    c_mu = 0 ->
    f_eta = 1 + eps_eta ->
    F_mu = c_mu * K_mu ->
    F_eta = f_eta * K_eta ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\ 
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                          gamma * dot N w (phi s_next))) /\ 
    (B * c_w = eta_w / sqrt (INR N)) /\ 
    (sqrt B * kw = eta_w / sqrt (INR N)) /\ 
    (B * c_w * K = sqrt B * kw * K) /\ 
    (B * c_pi = eta_pi / sqrt (INR M)) /\ 
    (B * c_eta = eta_f / sqrt (INR M)) /\ 
    (c_mu * K_mu = 0) /\ 
    ((1 + eps_pi) * k_pi = k_pi + eps_pi * k_pi) /\ 
    (f_eta * K_eta = K_eta + eps_eta * K_eta) /\ 
    (F_mu = 0) /\ 
    (F_eta = K_eta + eps_eta * K_eta).
Proof.
  intros Y1 Y2 t1 t2 G N M gamma B phi w w_R s s_next
         eta_w eta_pi eta_f eps_pi eps_eta
         c_w c_pi c_mu c_eta kw k_pi K K_mu K_eta
         f_eta F_mu F_eta
         HN HM HB Hcw Hkw Hcpi Hceta Hcmu Hf HFmu HFeta.
  assert (Hdiv : forall x y a c : R,
      x <> 0 -> y <> 0 -> c = a / (x * y) -> x * c = a / y).
  { intros x y a c Hx Hy Hc.
    rewrite Hc.
    field; nra. }
  assert (Hsn_pos : 0 < sqrt (INR N)) by (apply sqrt_lt_R0; lra).
  assert (Hsnz : sqrt (INR N) <> 0) by lra.
  assert (Hsm_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; lra).
  assert (Hsmz : sqrt (INR M) <> 0) by lra.
  assert (HBnz : B <> 0) by lra.
  assert (HsB_pos : 0 < sqrt B) by (apply sqrt_lt_R0; lra).
  assert (HsBnz : sqrt B <> 0) by lra.
  assert (Hdirac :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
    G t1 (t2 t1)).
  { exact (eq06_dirac_embedding_elimination t1 t2 G). }
  assert (Htd :
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
    / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) +
                       gamma * dot N w (phi s_next))).
  { exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN). }
  assert (Hcw_scaled : B * c_w = eta_w / sqrt (INR N)).
  { exact (Hdiv B (sqrt (INR N)) eta_w c_w HBnz Hsnz Hcw). }
  assert (Hkw_scaled : sqrt B * kw = eta_w / sqrt (INR N)).
  { exact (Hdiv (sqrt B) (sqrt (INR N)) eta_w kw HsBnz Hsnz Hkw). }
  assert (Hcpi_scaled : B * c_pi = eta_pi / sqrt (INR M)).
  { exact (Hdiv B (sqrt (INR M)) eta_pi c_pi HBnz Hsmz Hcpi). }
  assert (Hceta_scaled : B * c_eta = eta_f / sqrt (INR M)).
  { exact (Hdiv B (sqrt (INR M)) eta_f c_eta HBnz Hsmz Hceta). }
  assert (Hcouple : B * c_w * K = sqrt B * kw * K).
  { rewrite Hcw_scaled, Hkw_scaled. ring. }
  assert (HcmuK : c_mu * K_mu = 0).
  { rewrite Hcmu. ring. }
  assert (Hpi_mult : (1 + eps_pi) * k_pi = k_pi + eps_pi * k_pi).
  { ring. }
  assert (Heta_K : f_eta * K_eta = K_eta + eps_eta * K_eta).
  { rewrite Hf. ring. }
  assert (HFmu_zero : F_mu = 0).
  { rewrite HFmu, Hcmu. ring. }
  assert (HFeta_split : F_eta = K_eta + eps_eta * K_eta).
  { rewrite HFeta, Hf. ring. }
  repeat split; assumption.
Qed.
