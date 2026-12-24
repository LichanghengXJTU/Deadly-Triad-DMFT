From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem Step07_path_pair :
  forall (A I:nat) (tA tI:nat -> nat) (LU U:Mat),
  (forall a i, (tI i <= tA a)%nat -> U a i = 0) ->
  (forall a i, (tA a < tI i)%nat -> LU a i = 0) ->
  sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0.
Proof.
  intros A I tA tI LU U hu hl.
  transitivity (sumN A (fun _ => 0)).
  - apply sumN_ext. intros a ha.
    transitivity (sumN I (fun _ => 0)).
    + apply sumN_ext. intros i hi.
      destruct (le_lt_dec (tI i) (tA a)) as [H|H].
      * rewrite (hu a i H). ring.
      * rewrite (hl a i H). ring.
    + apply sumN_zero.
  - apply sumN_zero.
Qed.

Lemma Step07_pure : forall (D:nat) (L X:Mat),
  (forall i j, L i j=0) -> sumN D (fun i => sumN D (fun j => L i j * X i j))=0.
Proof.
  intros D L X hz. transitivity (sumN D (fun _ => 0)).
  - apply sumN_ext. intros i _. transitivity (sumN D (fun _ => 0)).
    + apply sumN_ext. intros j _. rewrite hz. ring.
    + apply sumN_zero.
  - apply sumN_zero.
Qed.

Lemma Step07_gram : forall (D S_cnt s:nat) (Z:Mat) (c:Vec) (b r:R),
    b + r * sumN D (fun j => Z s j *
       (r * sumN S_cnt (fun u => Z u j * c u))) =
     b + sumN S_cnt (fun u => gram_from_Phi D (r * r) Z s u * c u).
Proof.
  intros D S_cnt s Z c b r. f_equal.
  unfold gram_from_Phi. rewrite <- sumN_scale_l.
  transitivity (sumN D (fun j => sumN S_cnt (fun u => r * (Z s j * (r * (Z u j * c u)))))).
  - apply sumN_ext. intros j _. rewrite !sumN_scale_l. reflexivity.
  - rewrite sumN_comm. apply sumN_ext. intros u _.
    rewrite <- sumN_scale_l, <- sumN_scale_r. apply sumN_ext. intros j _. ring.
Qed.

(* Step06 entrywise variations and response support. The support and pure-response hypotheses are explicit. *)
(* Time labels include all sectors. The projection uses accumulated coefficients, including each policy offset. *)
Theorem v0264_step07_causal_saddle_reduction :
  forall (A I : nat)
    (tA tI : nat -> nat)
    (LU U : Mat)
    (Hpath Qpath LHpath LQpath : Mat)
    (N M S_cnt s : nat)
    (Phi Psi : Mat)
    (cW cPi cMu cEta : Vec)
    (bPi bMu B : R)
    (hObs uObs dObs Caa Cba Cbb : R)
    (h0 u0 q0 lh lu lq dh du dq dlh dlu dlq t : R)
    (yD yTau cw cpi Fw Fpi Hdd Hdt Htt Qww Qpp Qwp LUwd LUwt LUpd LUpt : R),
    (forall a i, (tI i <= tA a)%nat -> U a i = 0) ->
    (forall a i, (tA a < tI i)%nat -> LU a i = 0) ->
    (forall i j, LHpath i j = 0) ->
    (forall a b, LQpath a b = 0) ->
    ((B * (lh * (h0+t*dh) / 2 + lu * (u0+t*du) + lq * (q0+t*dq) / 2)
     - B * (lh * hObs / 2 + lu * uObs + (q0+t*dq) * dObs / 2)
     - ((h0+t*dh) * Caa / 2 + (u0+t*du) * Cba + lq * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dh * (B * lh - Caa) / 2 + du * (B * lu - Cba) + dq * B * (lq - dObs) / 2)) /\
    ((B * ((lh+t*dlh) * h0 / 2 + (lu+t*dlu) * u0 + (lq+t*dlq) * q0 / 2)
     - B * ((lh+t*dlh) * hObs / 2 + (lu+t*dlu) * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + (lq+t*dlq) * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dlh * B * (h0 - hObs) / 2 + dlu * B * (u0 - uObs) + dlq * (B * q0 - Cbb) / 2)) /\
    (sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0) /\
    (B * (sumN I (fun i => sumN I (fun j => LHpath i j * Hpath i j)) / 2 +
      sumN A (fun a => sumN I (fun i => LU a i * U a i)) +
      sumN A (fun a => sumN A (fun b => LQpath a b * Qpath a b)) / 2) = 0) /\
    (0 + (1 / sqrt (INR N)) * sumN N (fun j => Phi s j *
       ((1 / sqrt (INR N)) * sumN S_cnt (fun u => Phi u j * cW u))) =
     0 + sumN S_cnt (fun u => gram_from_Phi N ((1 / sqrt (INR N)) * (1 / sqrt (INR N))) Phi s u * cW u)) /\
    (bPi + (1 / sqrt (INR M)) * sumN M (fun j => Psi s j *
       ((1 / sqrt (INR M)) * sumN S_cnt (fun u => Psi u j * cPi u))) =
     bPi + sumN S_cnt (fun u => gram_from_Phi M ((1 / sqrt (INR M)) * (1 / sqrt (INR M))) Psi s u * cPi u)) /\
    (bMu + (1 / sqrt (INR M)) * sumN M (fun j => Psi s j *
       ((1 / sqrt (INR M)) * sumN S_cnt (fun u => Psi u j * cMu u))) =
     bMu + sumN S_cnt (fun u => gram_from_Phi M ((1 / sqrt (INR M)) * (1 / sqrt (INR M))) Psi s u * cMu u)) /\
    (1 + (1 / sqrt (INR M)) * sumN M (fun j => Psi s j *
       ((1 / sqrt (INR M)) * sumN S_cnt (fun u => Psi u j * cEta u))) =
     1 + sumN S_cnt (fun u => gram_from_Phi M ((1 / sqrt (INR M)) * (1 / sqrt (INR M))) Psi s u * cEta u)) /\
    (S_collective_pair B (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) = 0) /\
    (S_traj_single_exponent cw cpi 0 yD yTau Fw Fpi 0
      (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * yTau * Hdt + yTau ^ 2 * Htt)).
Proof.
  intros A I tA tI LU U Hpath Qpath LHpath LQpath N M S_cnt s Phi Psi cW cPi cMu cEta bPi bMu B hObs uObs dObs Caa Cba Cbb h0 u0 q0 lh lu lq dh du dq dlh dlu dlq t yD yTau cw cpi Fw Fpi Hdd Hdt Htt Qww Qpp Qwp LUwd LUwt LUpd LUpt hu hl hh hq.
  pose proof (Step07_path_pair A I tA tI LU U hu hl) as hp.
  split.
  { unfold Rdiv; ring. }
  split.
  { unfold Rdiv; ring. }
  split.
  { exact hp. }
  split.
  { rewrite hp. rewrite (Step07_pure I LHpath Hpath hh), (Step07_pure A LQpath Qpath hq). unfold Rdiv; ring. }
  split.
  { apply Step07_gram. }
  split.
  { apply Step07_gram. }
  split.
  { apply Step07_gram. }
  split.
  { apply Step07_gram. }
  split.
  { unfold S_collective_pair, zero_U_OP, zero_LQ_LH_Conj. cbn. unfold Rdiv; ring. }
  { unfold S_traj_single_exponent, zero_U_OP, zero_LQ_LH_Conj. cbn. unfold Rdiv; ring. }
Qed.
