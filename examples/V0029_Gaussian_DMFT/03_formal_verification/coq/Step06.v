From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Fixpoint v0029_sum (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => v0029_sum k f + f k
  end.

Lemma v0029_sum_add_const :
  forall (n : nat) (f : nat -> R) (k : R),
    v0029_sum n (fun b : nat => f b + k) =
    v0029_sum n f + INR n * k.
Proof.
  intros n f k.
  induction n as [| n IH].
  - simpl. ring.
  - rewrite S_INR.
    simpl.
    rewrite IH.
    ring.
Qed.

Lemma v0029_scale_k :
  forall (B : nat) (c Squad T : R),
    INR B * c = 1 ->
    INR B * (- c * Squad + c * T) = - Squad + T.
Proof.
  intros B c Squad T H.
  replace (INR B * (- c * Squad + c * T))
    with ((INR B * c) * (- Squad + T)) by ring.
  rewrite H.
  ring.
Qed.

Definition v0029_hcross
    (LHdd LHdt LHtt Hdd Hdt Htt : R) : R :=
  LHdd * Hdd + LHdt * Hdt + LHtt * Htt.

Definition v0029_ucross
    (LUwd LUwt LUpd LUpt LUmud LUmut
     Uwd Uwt Upd Upt Umud Umut : R) : R :=
  LUwd * Uwd + LUwt * Uwt + LUpd * Upd + LUpt * Upt +
  LUmud * Umud + LUmut * Umut.

Definition v0029_qcross
    (LQww LQwp LQwmu LQpp LQpmu LQmumu
     Qww Qwp Qwmu Qpp Qpmu Qmumu : R) : R :=
  LQww * Qww + LQwp * Qwp + LQwmu * Qwmu +
  LQpp * Qpp + LQpmu * Qpmu + LQmumu * Qmumu.

Definition v0029_S_pair
    (Squad Hc Uc Qc Hchat Uchat Qchat : R) : R :=
  Squad + (Hc - Hchat) + (Uc - Uchat) + (Qc - Qchat).

Definition v0029_S_AC (Hc Uc Qc : R) : R :=
  - Hc - Uc - Qc.

Definition v0029_S_traj
    (c Squad Hhat Uhat Qhat SGA : R) : R :=
  SGA + (- c * Squad + c * (Hhat + Uhat + Qhat)).

Theorem v0029_step06_macro_action_three_part_split :
  forall (B : nat) (c Squad : R)
         (LHdd LHdt LHtt Hdd Hdt Htt Hhatdd Hhatdt Hhattt : R)
         (LUwd LUwt LUpd LUpt LUmud LUmut
          Uwd Uwt Upd Upt Umud Umut
          Uhatwd Uhatwt Uhatpd Uhatpt Uhatmud Uhatmut : R)
         (LQww LQwp LQwmu LQpp LQpmu LQmumu
          Qww Qwp Qwmu Qpp Qpmu Qmumu
          Qhatww Qhatwp Qhatwmu Qhatpp Qhatpmu Qhatmumu : R)
         (SGA : nat -> R),
    (0 < B)%nat ->
    INR B * c = 1 ->
    v0029_S_pair Squad
      (v0029_hcross LHdd LHdt LHtt Hdd Hdt Htt)
      (v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uwd Uwt Upd Upt Umud Umut)
      (v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qww Qwp Qwmu Qpp Qpmu Qmumu)
      (v0029_hcross LHdd LHdt LHtt Hhatdd Hhatdt Hhattt)
      (v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uhatwd Uhatwt Uhatpd Uhatpt Uhatmud Uhatmut)
      (v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qhatww Qhatwp Qhatwmu Qhatpp Qhatpmu Qhatmumu) +
    v0029_S_AC
      (v0029_hcross LHdd LHdt LHtt Hdd Hdt Htt)
      (v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uwd Uwt Upd Upt Umud Umut)
      (v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qww Qwp Qwmu Qpp Qpmu Qmumu) +
    v0029_sum B (fun b : nat =>
      v0029_S_traj c Squad
        (v0029_hcross LHdd LHdt LHtt Hhatdd Hhatdt Hhattt)
        (v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uhatwd Uhatwt Uhatpd Uhatpt Uhatmud Uhatmut)
        (v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qhatww Qhatwp Qhatwmu Qhatpp Qhatpmu Qhatmumu)
        (SGA b)) =
    v0029_sum B SGA.
Proof.
  intros B c Squad
         LHdd LHdt LHtt Hdd Hdt Htt Hhatdd Hhatdt Hhattt
         LUwd LUwt LUpd LUpt LUmud LUmut
         Uwd Uwt Upd Upt Umud Umut
         Uhatwd Uhatwt Uhatpd Uhatpt Uhatmud Uhatmut
         LQww LQwp LQwmu LQpp LQpmu LQmumu
         Qww Qwp Qwmu Qpp Qpmu Qmumu
         Qhatww Qhatwp Qhatwmu Qhatpp Qhatpmu Qhatmumu
         SGA HB HBc.
  set (Hc := v0029_hcross LHdd LHdt LHtt Hdd Hdt Htt).
  set (Uc := v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uwd Uwt Upd Upt Umud Umut).
  set (Qc := v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qww Qwp Qwmu Qpp Qpmu Qmumu).
  set (Hhatc := v0029_hcross LHdd LHdt LHtt Hhatdd Hhatdt Hhattt).
  set (Uhatc := v0029_ucross LUwd LUwt LUpd LUpt LUmud LUmut Uhatwd Uhatwt Uhatpd Uhatpt Uhatmud Uhatmut).
  set (Qhatc := v0029_qcross LQww LQwp LQwmu LQpp LQpmu LQmumu Qhatww Qhatwp Qhatwmu Qhatpp Qhatpmu Qhatmumu).
  unfold v0029_S_pair, v0029_S_AC, v0029_S_traj.
  rewrite (v0029_sum_add_const B SGA (- c * Squad + c * (Hhatc + Uhatc + Qhatc))).
  rewrite (v0029_scale_k B c Squad (Hhatc + Uhatc + Qhatc) HBc).
  set (SumSGA := v0029_sum B SGA).
  ring.
Qed.
