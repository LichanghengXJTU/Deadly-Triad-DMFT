From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition Spair3 (ii OB Lag : R) : R := ii * OB / 2 + Lag / 2.
Definition SAC3 (ii OB OBmic Lag : R) : R := - (ii * OB / 2) + ii * OBmic / 2 - Lag.
Definition Straj3 (Skin Lag : R) : R := Skin + Lag / 2.
Definition SGA3 (ii Skin OBmic : R) : R := Skin + ii * OBmic / 2.

Theorem v0028_step06_macro_action_three_part_split :
  forall (B : nat) (kw kpi kmu cw cpi cmu ii OB OBmic Lag Skin : R),
    (0 < B)%nat ->
    cw = kw / sqrt (INR B) ->
    cpi = kpi / sqrt (INR B) ->
    cmu = kmu / sqrt (INR B) ->
    kmu = 0 ->
    cw = kw / sqrt (INR B) /\
    cpi = kpi / sqrt (INR B) /\
    cmu = 0 /\
    Spair3 ii OB Lag + SAC3 ii OB OBmic Lag + Straj3 Skin Lag = SGA3 ii Skin OBmic.
Proof.
  intros B kw kpi kmu cw cpi cmu ii OB OBmic Lag Skin HB Hcw Hcpi Hcmu Hkmu.
  repeat split.
  - exact Hcw.
  - exact Hcpi.
  - rewrite Hcmu.
    rewrite Hkmu.
    unfold Rdiv.
    ring.
  - unfold Spair3, SAC3, Straj3, SGA3.
    field; lra.
Qed.
