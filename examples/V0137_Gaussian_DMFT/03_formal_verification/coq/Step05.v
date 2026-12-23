From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_inner (N : nat) (invB : R) (K x y : Vec) : R :=
  invB * dot N (fun b => K b * x b) y.

Definition Step05_Q3 (q00 q11 q22 q01 q02 q12 : R) : nat -> nat -> R :=
  fun a c =>
    match a with
    | O => match c with
           | O => q00
           | S O => q01
           | S (S O) => q02
           | _ => 0
           end
    | S O => match c with
             | O => q01
             | S O => q11
             | S (S O) => q12
             | _ => 0
             end
    | S (S O) => match c with
                 | O => q02
                 | S O => q12
                 | S (S O) => q22
                 | _ => 0
                 end
    | _ => 0
    end.

Definition Step05_U32
    (u00 u01 u10 u11 u20 u21 : R) : nat -> nat -> R :=
  fun a v =>
    match a with
    | O => match v with O => u00 | S O => u01 | _ => 0 end
    | S O => match v with O => u10 | S O => u11 | _ => 0 end
    | S (S O) => match v with O => u20 | S O => u21 | _ => 0 end
    | _ => 0
    end.

Definition Step05_H2 (h00 h01 h11 : R) : nat -> nat -> R :=
  fun v w =>
    match v with
    | O => match w with O => h00 | S O => h01 | _ => 0 end
    | S O => match w with O => h01 | S O => h11 | _ => 0 end
    | _ => 0
    end.

Definition Step05_W3 (X : Param3) : Vec :=
  fun a =>
    match a with
    | O => p_w X 0%nat
    | S O => p_pi X 0%nat
    | _ => p_mu X 0%nat
    end.

Definition Step05_u2 (u : Vec) : Vec :=
  fun v => match v with O => u 0%nat | _ => u 1%nat end.

Definition Step05_eq11_grouping_reference :=
  eq11_S_GA_grouped_by_order_parameters.

Theorem v0137_step05_grouped_order_parameters :
  forall (B : nat) (invB : R)
         (K Gw Gpi Gmu kc ka : Vec)
         (q00 q11 q22 q01 q02 q12 : R)
         (u00 u01 u10 u11 u20 u21 : R)
         (h00 h01 h11 : R)
         (X : Param3) (u : Vec),
    Step05_inner B invB K (fun b => kc b * Gw b) (fun b => kc b * Gw b)
      = invB * sumN B (fun b => K b * (kc b) ^ 2 * (Gw b) ^ 2) /\
    Step05_inner B invB K (fun b => ka b * Gpi b) (fun b => ka b * Gpi b)
      = invB * sumN B (fun b => K b * (ka b) ^ 2 * (Gpi b) ^ 2) /\
    Step05_inner B invB K (fun b => kc b * Gw b) (fun b => ka b * Gpi b)
      = invB * sumN B (fun b => K b * kc b * ka b * Gw b * Gpi b) /\
    (- (1 / 2)) *
      ( sumN 3%nat (fun a => sumN 3%nat (fun c =>
          Step05_Q3 q00 q11 q22 q01 q02 q12 a c * Step05_W3 X a * Step05_W3 X c))
        + 2 * sumN 3%nat (fun a => sumN 2%nat (fun v =>
          Step05_U32 u00 u01 u10 u11 u20 u21 a v * Step05_W3 X a * Step05_u2 u v))
        + sumN 2%nat (fun v => sumN 2%nat (fun w =>
          Step05_H2 h00 h01 h11 v w * Step05_u2 u v * Step05_u2 u w)) )
      = (- (1 / 2)) *
        ( q00 * p_w X 0%nat * p_w X 0%nat
          + q11 * p_pi X 0%nat * p_pi X 0%nat
          + q22 * p_mu X 0%nat * p_mu X 0%nat
          + 2 * q01 * p_w X 0%nat * p_pi X 0%nat
          + 2 * q02 * p_w X 0%nat * p_mu X 0%nat
          + 2 * q12 * p_pi X 0%nat * p_mu X 0%nat
          + 2 * (u00 * p_w X 0%nat * u 0%nat + u01 * p_w X 0%nat * u 1%nat
               + u10 * p_pi X 0%nat * u 0%nat + u11 * p_pi X 0%nat * u 1%nat
               + u20 * p_mu X 0%nat * u 0%nat + u21 * p_mu X 0%nat * u 1%nat)
          + (h00 * u 0%nat * u 0%nat + 2 * h01 * u 0%nat * u 1%nat + h11 * u 1%nat * u 1%nat) ).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - unfold Step05_inner, dot.
    apply (f_equal (fun z : R => invB * z)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - unfold Step05_inner, dot.
    apply (f_equal (fun z : R => invB * z)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - unfold Step05_inner, dot.
    apply (f_equal (fun z : R => invB * z)).
    apply sumN_ext.
    intros b Hb.
    ring.
  - apply (f_equal (fun z : R => (- (1 / 2)) * z)).
    unfold Step05_Q3, Step05_U32, Step05_H2, Step05_W3, Step05_u2.
    simpl.
    ring.
Qed.
