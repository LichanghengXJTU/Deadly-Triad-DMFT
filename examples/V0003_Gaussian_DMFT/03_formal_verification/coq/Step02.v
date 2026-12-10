From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0003_step02_dirac_embedding_and_td_decomp :
  forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
         (s s_next : nat)
         (cw cpi kw ka rhoDeltaPhi rhoDeltaPsi Rres tau sigmu xi sigpi
          etaw etapi etamu cmu Bbatch Ndim Mdim : R),
    0 < INR N ->
    0 < Bbatch ->
    sigpi <> 0 ->
    etamu = 0 ->
    cw = etaw / (Bbatch * sqrt Ndim) ->
    kw = sqrt Bbatch * cw ->
    cpi = etapi / (Bbatch * sqrt Mdim) ->
    cmu = etamu / (Bbatch * sqrt Mdim) ->
    Rres = tau + sigmu * xi ->
    and (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
      (and
        (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next)))
        (and
          (cmu = 0)
          (and
            (cw * rhoDeltaPhi + cpi * ka * rhoDeltaPsi * Rres / sigpi^2 =
              kw * rhoDeltaPhi / sqrt Bbatch +
              (cpi * ka * rhoDeltaPsi * tau / sigpi^2 +
               cpi * ka * rhoDeltaPsi * sigmu * xi / sigpi^2))
            (cmu * rhoDeltaPsi * Rres / sigpi^2 = 0)))).
Proof.
  intros Y1 Y2 t1 t2 G N gamma phi w w_R s s_next
         cw cpi kw ka rhoDeltaPhi rhoDeltaPsi Rres tau sigmu xi sigpi
         etaw etapi etamu cmu Bbatch Ndim Mdim
         HN HBpos Hsigpi Hetamu Hcw Hkw Hcpi Hcmu HRres.
  split.
  { exact (eq06_dirac_embedding_elimination t1 t2 G). }
  split.
  { exact (eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next HN). }
  split.
  { rewrite Hcmu, Hetamu. apply Rdiv_0_l. }
  split.
  { assert (Hsb_pos : 0 < sqrt Bbatch)
      by (apply sqrt_lt_R0; lra).
    assert (Hsb_neq : sqrt Bbatch <> 0).
    { intro Hs. rewrite Hs in Hsb_pos. lra. }
    assert (Hfw : kw * rhoDeltaPhi / sqrt Bbatch = cw * rhoDeltaPhi).
    { rewrite Hkw. field; try exact Hsb_neq; nra. }
    assert (Hsig2 : sigpi ^ 2 <> 0).
    { intro Hs. apply Hsigpi. nra. }
    rewrite Hfw.
    rewrite HRres.
    field; try exact Hsigpi; try exact Hsig2; nra. }
  { rewrite Hcmu, Hetamu.
    rewrite Rdiv_0_l.
    rewrite Rmult_0_l.
    rewrite Rmult_0_l.
    apply Rdiv_0_l. }
Qed.
