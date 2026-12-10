From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Fixpoint v06_sumN (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => f k + v06_sumN k f
  end.

Definition v06_avg (B : nat) (x : R) : R := x / INR B.

Definition v06_Spair
  (B : nat)
  (Sx2 Sgwx Sgpx Sgmx Sgw2 Sgp2 Sgm2 Sgwp Sgwm Sgpm : R)
  (LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm cw cpi cmu : R) : R :=
  (INR B / 2) *
  ( LH * v06_avg B Sx2
    + 2 * (LUw * v06_avg B Sgwx + LUp * v06_avg B Sgpx + LUm * v06_avg B Sgmx)
    + (LQww * v06_avg B Sgw2 + 2 * LQwp * v06_avg B Sgwp
        + 2 * LQwm * v06_avg B Sgwm + LQpp * v06_avg B Sgp2
        + 2 * LQpm * v06_avg B Sgpm + LQmm * v06_avg B Sgm2)
    - v06_avg B Sx2 * v06_avg B Sx2
    - 2 * (cw * v06_avg B Sgwx * v06_avg B Sgwx
           + cpi * v06_avg B Sgpx * v06_avg B Sgpx
           + cmu * v06_avg B Sgmx * v06_avg B Sgmx)
    - (cw * cw * v06_avg B Sgw2 * v06_avg B Sgw2
        + cpi * cpi * v06_avg B Sgp2 * v06_avg B Sgp2
        + cmu * cmu * v06_avg B Sgm2 * v06_avg B Sgm2
        + 2 * cw * cpi * v06_avg B Sgwp * v06_avg B Sgwp
        + 2 * cw * cmu * v06_avg B Sgwm * v06_avg B Sgwm
        + 2 * cpi * cmu * v06_avg B Sgpm * v06_avg B Sgpm)).

Definition v06_SAC
  (Sx2 Sgwx Sgpx Sgmx Sgw2 Sgp2 Sgm2 Sgwp Sgwm Sgpm : R)
  (LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm : R) : R :=
  - (1/2) *
  ( LH * Sx2
    + 2 * (LUw * Sgwx + LUp * Sgpx + LUm * Sgmx)
    + (LQww * Sgw2 + 2 * LQwp * Sgwp + 2 * LQwm * Sgwm
        + LQpp * Sgp2 + 2 * LQpm * Sgpm + LQmm * Sgm2)).

Definition v06_CorrAgg
  (B : nat) (Sx2 Sgwx Sgpx Sgmx Sgw2 Sgp2 Sgm2 Sgwp Sgwm Sgpm : R)
  (cw cpi cmu : R) : R :=
  (1/2) *
  ( v06_avg B Sx2 * Sx2
    + 2 * (cw * v06_avg B Sgwx * Sgwx
           + cpi * v06_avg B Sgpx * Sgpx
           + cmu * v06_avg B Sgmx * Sgmx)
    + (cw * cw * v06_avg B Sgw2 * Sgw2
        + cpi * cpi * v06_avg B Sgp2 * Sgp2
        + cmu * cmu * v06_avg B Sgm2 * Sgm2
        + 2 * cw * cpi * v06_avg B Sgwp * Sgwp
        + 2 * cw * cmu * v06_avg B Sgwm * Sgwm
        + 2 * cpi * cmu * v06_avg B Sgpm * Sgpm)).

Theorem v0006_step06_macro_action_three_part_split :
  forall (B : nat) (x gw gp gm : nat -> R)
         (LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm cw cpi cmu T : R),
    (0 < B)%nat ->
    v06_Spair B
      (v06_sumN B (fun b => x b * x b))
      (v06_sumN B (fun b => gw b * x b))
      (v06_sumN B (fun b => gp b * x b))
      (v06_sumN B (fun b => gm b * x b))
      (v06_sumN B (fun b => gw b * gw b))
      (v06_sumN B (fun b => gp b * gp b))
      (v06_sumN B (fun b => gm b * gm b))
      (v06_sumN B (fun b => gw b * gp b))
      (v06_sumN B (fun b => gw b * gm b))
      (v06_sumN B (fun b => gp b * gm b))
      LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm cw cpi cmu
    +
    v06_SAC
      (v06_sumN B (fun b => x b * x b))
      (v06_sumN B (fun b => gw b * x b))
      (v06_sumN B (fun b => gp b * x b))
      (v06_sumN B (fun b => gm b * x b))
      (v06_sumN B (fun b => gw b * gw b))
      (v06_sumN B (fun b => gp b * gp b))
      (v06_sumN B (fun b => gm b * gm b))
      (v06_sumN B (fun b => gw b * gp b))
      (v06_sumN B (fun b => gw b * gm b))
      (v06_sumN B (fun b => gp b * gm b))
      LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm
    + T
    =
    T -
    v06_CorrAgg B
      (v06_sumN B (fun b => x b * x b))
      (v06_sumN B (fun b => gw b * x b))
      (v06_sumN B (fun b => gp b * x b))
      (v06_sumN B (fun b => gm b * x b))
      (v06_sumN B (fun b => gw b * gw b))
      (v06_sumN B (fun b => gp b * gp b))
      (v06_sumN B (fun b => gm b * gm b))
      (v06_sumN B (fun b => gw b * gp b))
      (v06_sumN B (fun b => gw b * gm b))
      (v06_sumN B (fun b => gp b * gm b))
      cw cpi cmu.
Proof.
  intros B x gw gp gm LH LUw LUp LUm LQww LQwp LQwm LQpp LQpm LQmm cw cpi cmu T HBpos.
  remember (v06_sumN B (fun b => x b * x b)) as Sx2 eqn:HSx2.
  remember (v06_sumN B (fun b => gw b * x b)) as Sgwx eqn:HSgwx.
  remember (v06_sumN B (fun b => gp b * x b)) as Sgpx eqn:HSgpx.
  remember (v06_sumN B (fun b => gm b * x b)) as Sgmx eqn:HSgmx.
  remember (v06_sumN B (fun b => gw b * gw b)) as Sgw2 eqn:HSgw2.
  remember (v06_sumN B (fun b => gp b * gp b)) as Sgp2 eqn:HSgp2.
  remember (v06_sumN B (fun b => gm b * gm b)) as Sgm2 eqn:HSgm2.
  remember (v06_sumN B (fun b => gw b * gp b)) as Sgwp eqn:HSgwp.
  remember (v06_sumN B (fun b => gw b * gm b)) as Sgwm eqn:HSgwm.
  remember (v06_sumN B (fun b => gp b * gm b)) as Sgpm eqn:HSgpm.
  unfold v06_Spair, v06_SAC, v06_CorrAgg, v06_avg.
  assert (HB : INR B <> 0) by (apply Rgt_not_eq; apply lt_0_INR; exact HBpos).
  field; try exact HB; nra.
Qed.
