From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0234Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0234_ngq_step01_markov_trace_fgf.
Check @v0234_ngq_step02_dirac_and_kesten_step.
Check @v0234_ngq_step03_fourier_trace_split.
Check @v0234_ngq_step04_trace_36_term_expansion.
Check @v0234_ngq_step05_trace_Q_parameters.
Check @v0234_ngq_step06_weighted_macro_split.
Check @v0234_ngq_step07_kernel_span_projection.
Check @v0234_ngq_step08_functional_measure_pushforward.
Check @v0234_ngq_step09_compact_measure_pole_elimination.
Check @v0234_ngq_step10_frechet_covariance_evolution.
Check @v0234_ngq_step11_cramer_quenched_and_gram_isometry.

(* The two physical rows may use distinct normalized feature columns
   and visit indices on the same batch b and trajectory q. *)
Definition trackedCharge (S B : nat) (u : nat -> R) (x g : nat -> nat -> R)
    (s : nat -> nat -> nat) (q : nat) : R :=
  sumN S (fun j => u j * (x q j +
    sumN B (fun b => if Nat.eq_dec (s q b) j then g q b else 0))).

Definition trackedOld (S : nat) (u : nat -> R) (x : nat -> nat -> R) (q : nat) : R :=
  sumN S (fun j => u j * x q j).

Definition trackedDraw (B : nat) (u : nat -> R) (g : nat -> nat -> R)
    (s : nat -> nat -> nat) (q : nat) : R :=
  sumN B (fun b => u (s q b) * g q b).

Lemma trackedVisit (S i : nat) (u : nat -> R) (h : R) (hi : (i < S)%nat) :
    sumN S (fun j => u j * (if Nat.eq_dec i j then h else 0)) = u i * h.
Proof.
  induction S as [|n IH]; [lia|].
  cbn [sumN]. destruct (Nat.eq_dec i n) as [e|e].
  - subst i.
    assert (Hz : sumN n (fun j => u j * (if Nat.eq_dec n j then h else 0)) = 0).
    { transitivity (sumN n (fun _ => 0)); [|apply sumN_zero]. apply sumN_ext. intros j hj.
      destruct (Nat.eq_dec n j); [lia|ring]. }
    rewrite Hz. ring.
  - rewrite IH by lia. ring.
Qed.

Lemma trackedProject (S B : nat) (u : nat -> R) (x g : nat -> nat -> R)
    (s : nat -> nat -> nat) (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (q : nat) :
    trackedCharge S B u x g s q = trackedOld S u x q + trackedDraw B u g s q.
Proof.
  unfold trackedCharge, trackedOld, trackedDraw.
  transitivity (sumN S (fun j => u j * x q j +
    sumN B (fun b => u j * (if Nat.eq_dec (s q b) j then g q b else 0)))).
  - apply sumN_ext. intros j _. rewrite sumN_scale_l. ring.
  - rewrite sumN_plus, sumN_comm. f_equal. apply sumN_ext.
    intros b hb. apply trackedVisit. apply hs. exact hb.
Qed.

Lemma trackedLinear (S : nat) (u : nat -> R) (x y : nat -> nat -> R) (a b : R) (q : nat) :
    trackedOld S u (fun r j => a*x r j + b*y r j) q =
      a*trackedOld S u x q + b*trackedOld S u y q.
Proof.
  unfold trackedOld. rewrite <- sumN_scale_l, <- sumN_scale_l, <- sumN_plus.
  apply sumN_ext. intros. ring.
Qed.

(* x and y are rows after the deterministic map. The marks g and f
   include their step sizes and the batch divisor. *)
Theorem trackedCovariance (S B Q : nat) (u v w : nat -> R) (x y g f : nat -> nat -> R)
    (s t : nat -> nat -> nat) (mx my mg mf : R)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat)
    (ht : forall q b, (b < B)%nat -> (t q b < S)%nat) :
    let X := fun q => trackedOld S u x q - mx in
    let Y := fun q => trackedOld S v y q - my in
    let G := fun q => trackedDraw B u g s q - mg in
    let F := fun q => trackedDraw B v f t q - mf in
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q).
Proof.
  cbv zeta. rewrite <- sumN_plus, <- sumN_plus, <- sumN_plus.
  apply sumN_ext. intros q _. rewrite (trackedProject S B u x g s hs), (trackedProject S B v y f t ht). ring.
Qed.

Theorem trackedBatch (S B q : nat) (phi psi : nat -> R) (cw cp cm rho td residual cf interest nextK learnedK traceK : nat -> nat -> R)
    (ew ep em pull sigmaPi ef discount : R) (s t : nat -> nat -> nat)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (ht : forall q b, (b < B)%nat -> (t q b < S)%nat) :
    let gw := fun q b => ew * (traceK q b) * rho q b * td q b / (INR B) in
    let gp := fun q b => ep * (learnedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (INR B)) in
    let gm := fun (_ _ : nat) => (0 : R) in
    let lp := fun q j => (1-ep*pull)*cp q j + (ep*pull)*cm q j in
    let lm := fun q j => em*cp q j + (1-em)*cm q j in
    let gf := fun q b => ef * (interest q b + discount * rho q b * learnedK q b - nextK q b) / (INR B) in
    trackedCharge S B phi cw gw s q = trackedOld S phi cw q + trackedDraw B phi gw s q /\
    trackedCharge S B psi lp gp s q = (1-ep*pull)*trackedOld S psi cp q + (ep*pull)*trackedOld S psi cm q + trackedDraw B psi gp s q /\
    trackedCharge S B psi lm gm s q = em*trackedOld S psi cp q + (1-em)*trackedOld S psi cm q /\
    trackedCharge S B psi cf gf t q = trackedOld S psi cf q + trackedDraw B psi gf t q
.
Proof.
  cbv zeta.
  split. { apply trackedProject. exact hs. }
  split. { rewrite (trackedProject _ _ _ _ _ _ hs), trackedLinear. reflexivity. }
  split.
  { rewrite (trackedProject _ _ _ _ _ _ hs), trackedLinear.
    unfold trackedDraw.
    assert (Hz : sumN B (fun b => psi (s q b) * 0) = 0).
    { transitivity (sumN B (fun _ => 0)); [|apply sumN_zero].
      apply sumN_ext. intros. ring. }
    rewrite Hz. ring. }
  apply trackedProject. exact ht.
Qed.
Theorem v0234_complete_dmft_derivation_certified :
  ((forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat) (p_cur : Vec) (P_mu : nat -> nat -> R)
         (sigma_pi sigma_mu tau r_obs : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1%R) ->
    (E_val Omega E (fun _ : Omega => 1%R) = 1%R) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0)
    /\ (E_val Omega E (fun _ : Omega => 1%R) = 1%R)
    /\ (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ ((sigma_mu / sigma_pi) *
          exp (- (r_obs ^ 2 / (2 * sigma_pi ^ 2)) +
               ((r_obs - tau) ^ 2 / (2 * sigma_mu ^ 2))) =
        (sigma_mu / sigma_pi) *
          (exp (- (r_obs ^ 2 / (2 * sigma_pi ^ 2))) *
           exp ((r_obs - tau) ^ 2 / (2 * sigma_mu ^ 2))))) /\
  (forall (mPi mMu sPi sMu xi : R), 0 < sPi -> 0 < sMu ->
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi /\
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi)) /\
  (forall (Fields : Type) (target : Fields) (update : Fields -> Param4)
    (test : Fields -> Param4 -> R)
    (N M B j a : nat) (s s_next : nat -> nat) (phi psi : nat -> Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : R)
    (eta : Vec) (eta_f : R)
    (p_zero : Vec)
    (q_mu : Vec)
    (F : Vec) (c_i c_j u_i u_j v_i v_j : R),
    (dirac_eval target (fun y => dirac_eval (update y) (fun z => test y z)) =
      test target (update target)) /\
    ((sampleReward a + gamma * proj_V N phi w (s_next a) - proj_V N phi w (s a)) =
      sampleReward a + (gamma * dot N w (phi (s_next a)) - dot N w (phi (s a))) / sqrt (INR N)) /\
    ((b_mu + dot M theta_mu (psi (s a)) / sqrt (INR M)) -
      (b_pi + dot M theta_pi (psi (s a)) / sqrt (INR M)) =
      b_mu - b_pi + (dot M theta_mu (psi (s a)) - dot M theta_pi (psi (s a))) / sqrt (INR M)) /\
    (theta_mu j + eta_mu * (theta_pi j - theta_mu j) =
      eta_mu * theta_pi j + (1 - eta_mu) * theta_mu j) /\
    (theta_pi j - eta_pi * lam * (theta_pi j - theta_mu j) =
      (1 - eta_pi * lam) * theta_pi j + eta_pi * lam * theta_mu j) /\
    ((eta_w / ((INR B) * sqrt (INR N))) * sumN B (fun b =>
      F b * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((INR B) * sqrt (INR N))) * F b * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) /\
    ((eta_pi / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (1 + dot M eta (psi (s b)) / sqrt (INR M)) * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((INR B) * sqrt (INR M))) * (1 + dot M eta (psi (s b)) / sqrt (INR M)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) /\
    ((eta_f / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b *
        (1 + dot M eta (psi (s b)) / sqrt (INR M)) -
        (1 + dot M eta (psi (s_next b)) / sqrt (INR M))) * psi (s_next b) j) =
      sumN B (fun b => (eta_f / ((INR B) * sqrt (INR M))) *
        (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b - 1 +
          (gamma * rho b * dot M eta (psi (s b)) - dot M eta (psi (s_next b))) / sqrt (INR M)) *
        psi (s_next b) j)) /\
    (((((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) ^ 2 =
      ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) ^ 2 +
      2 * gamma * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) * rho a * F a + gamma ^ 2 * rho a ^ 2 * F a ^ 2) /\
     ((c_i + u_i + v_i * F a) * (((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) =
       (c_i + u_i) * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) +
       ((c_i + u_i) * gamma * rho a + v_i * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a))) * F a +
       (v_i * gamma * rho a) * F a ^ 2) /\
     ((c_i + u_i + v_i * F a) * (c_j + u_j + v_j * F a) =
       (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F a +
       (v_i * v_j) * F a ^ 2))) /\
  (forall (L N M B : nat)
    (gamma sigPi etaW etaPi etaMu lam etaF : R)
    (X Xhat : nat -> Param4)
    (phi psi : nat -> nat -> Vec)
    (cur nxt : nat -> nat -> nat)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (traceIn Fhat : Mat)
    (nodeF nodeHat : Mat),
    let cw := etaW / ((INR B) * sqrt (INR N)) in
    let cpi := etaPi / ((INR B) * sqrt (INR M)) in
    let ceta := etaF / ((INR B) * sqrt (INR M)) in
    let invM := 1 / sqrt (INR M) in
    let fCur := fun (n b : nat) => nodeF n b in
    let fNxt := fun (n b : nat) => nodeF n (S b) in
    let traceF := fun (n b : nat) => match b with O => (match n with O => interest n (cur n O) | S m => traceIn m B end) | S _ => traceIn n b end in
    let aux := fun (n : nat) => (
      mkAuxB (deltaVal n)
      (tauVal n)
      (delHat n)
      (tauHat n)
      (fun b => traceF n b * rho n b * deltaVal n b)
      (fun b => fCur n b * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2))
      (fun _ => 0)) in
    let etaForce := fun (n b : nat) => interest n (nxt n b) + gamma * rho n b * fCur n b - fNxt n b in
    let zeroHat := fun (_ _ : nat) => (0 : R) in
    (sumN L (fun n => S_fourier_4sec_step_LHS N M M B gamma 0 1 cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n)
       (etaForce n) (fNxt n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((p4_pi (Xhat n)) j * (etaPi * lam * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
        - (p4_mu (Xhat n)) j * (etaMu * ((p4_pi (X n)) j - (p4_mu (X n)) j))))
    + sumN L (fun n => bPiHat n * (bPi (S n) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (S n) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN (S B) (fun b =>
        nodeHat n b * (nodeF n b - 1 - invM * dot M (p4_aux (X n)) (psi n (match b with O => cur n O | S a => nxt n a end)))))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * (traceF n (S b) - interest n (nxt n b) - gamma * rho n b * traceF n b)))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (p4_pi (Xhat n)) j * ((p4_pi (X n)) j - (p4_mu (X n)) j)
        + etaMu * (p4_mu (Xhat n)) j * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
    + sumN L (fun n => bPiHat n * (bPi (S n) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (S n) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN (S B) (fun b =>
        nodeHat n b * (nodeF n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * traceF n (S b) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN (S B) (fun b =>
        -(invM * nodeHat n b * dot M (p4_aux (X n)) (psi n (match b with O => cur n O | S a => nxt n a end))))))) /\
  ((forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      (fun _ : nat => 0) X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      (fun _ : nat => 0) X Xhat)) /\
  ((forall (P W D E B : nat) (K alpha beta X Xhat : Mat),
    (0 < B)%nat -> (forall p q, K p q = K q p) ->
    - (1/2) * step05_bil P W K
      (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat))
      (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat)) =
    - (1/2) * step05_op P W D D K alpha alpha X X
    - step05_op P W E D K beta alpha Xhat X
    - (INR B / 2) * (step05_op P W E E K beta beta Xhat Xhat / INR B)) /\
  (forall (B : nat) (F G : Vec),
    (0 < B)%nat ->
    (sumN B F / INR B) * (sumN B G / INR B) =
      sumN B (fun b => sumN B (fun c => F b * G c)) / (INR B)^2) /\
  (forall (B : nat) (sig2 gamma : R) (traceF feta fnext iNext rho delta Ract gOther : Vec),
    (sumN B (fun b => ((traceF b) * (rho b * delta b)) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (traceF b) ^ 2 * (rho b * delta b) ^ 2)) /\
    (sumN B (fun b => ((traceF b) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (traceF b) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (traceF b) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) /\
    (sumN B (fun b => ((traceF b) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (traceF b) * (rho b * delta b) * (iNext b - fnext b) + (traceF b) * (rho b * delta b) * gamma * rho b * feta b)) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (traceF b) * (rho b * delta b) + gamma * rho b * feta b * (traceF b) * (rho b * delta b))) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) /\
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0)))) /\
  (forall (P:nat) (A M D:Mat) (B H U Q h u d LH LU LQ:R),
  H=h -> U=u -> B*Q=sumN P (fun p => sumN P (D p)) ->
  B*(LH*H/2+LU*U+LQ*Q/2) - B*(LH*h/2+LU*u+Q*d/2) +
    sumN P (fun p => (-H/2) * sumN P (A p) + (-U) * sumN P (M p)
                     + (-LQ/2) * sumN P (D p)) =
    sumN P (fun p => (-h/2) * sumN P (A p) + (-u/2) * sumN P (M p)
                     + (-u/2) * sumN P (fun q => M q p)
                     + (-d/2) * sumN P (D p))) /\
  (forall (A I : nat)
    (tA tI : nat -> nat)
    (LU U : Mat)
    (Hpath Qpath LHpath LQpath : Mat)
    (N M S_cnt s : nat)
    (Phi Psi : Mat)
    (cW cPi cMu cEta : Vec)
    (bPi bMu B : R)
    (hObs uObs dObs Caa Cba Cbb : R)
    (h0 u0 q0 lh lu lq dh du dq dlh dlu dlq t : R),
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
     1 + sumN S_cnt (fun u => gram_from_Phi M ((1 / sqrt (INR M)) * (1 / sqrt (INR M))) Psi s u * cEta u))) /\
  ((forall (Hdd Hdt Htt uD utau yD ytau : R),
    let detH := Hdd * Htt - Hdt^2 in
  detH <> 0 ->
  let aD   := ( Htt * uD - Hdt * utau) / detH in
  let atau := (-Hdt * uD + Hdd * utau) / detH in
  (* Real part of -(1/2)*(y - i*a)^T H (y - i*a) - (1/2)*u^T H^{-1} u:
     Note (y - i*a)^2 = (y^2 - a^2) - 2*i*y*a, so Re[(y-ia)^T H (y-ia)] = y^T H y - a^T H a *)
  (- (1 / 2) * ((Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2)
                - (Hdd * aD^2 + 2 * Hdt * aD * atau + Htt * atau^2))
   - (1 / 2) * (uD * aD + utau * atau) =
   - (1 / 2) * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2))
  /\
  (* Imaginary part of -(1/2)*(y - i*a)^T H (y - i*a):
     Im[-(1/2)*(y - i*a)^T H (y - i*a)] = y^T H a = yD * uD + ytau * utau! *)
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
   yD * uD + ytau * utau)
  /\
  (* Explicit 2D Gaussian quadratic exponent -(1/2)*u^T H^{-1} u: *)
  (- (1 / 2) * (uD * aD + utau * atau) =
   - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2))) /\
    (forall (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
    sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k))) /\
    (forall (interestNext gamma rho F : R),
       (interestNext + gamma * rho * F) ^ 2 =
       interestNext ^ 2 + 2 * interestNext * gamma * rho * F + (gamma * rho) ^ 2 * F ^ 2) /\
    (forall (iNext iAfter gamma rhoCurrent rhoNext F : R),
       iAfter + gamma * rhoNext * (iNext + gamma * rhoCurrent * F) =
       iAfter + gamma * rhoNext * iNext + gamma ^ 2 * rhoNext * rhoCurrent * F)) /\
  (((forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2))) /\
  (forall xi tau : R,
    rho_from_densities 0 tau (4/5) 1 (tau+xi) =
      (5/4)*exp (xi^2/2 - (25/32)*(xi+tau)^2)) /\
  (forall xi tau : R,
    xi^2/2 - (25/32)*(xi+tau)^2 =
      -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2) /\
  (forall (Q : nat) (wq xi tau : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    sumN Q (fun q => wq q * ((5/4)*exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2))) <=
      (5/4)*exp ((25/18)*Btau^2)) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 0 < sm^2-sp^2 ->
    xi^2/2 - (tau+sm*xi)^2/(2*sp^2) =
      -((sm^2-sp^2)/(2*sp^2))*(xi+sm*tau/(sm^2-sp^2))^2 + tau^2/(2*(sm^2-sp^2))) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 0 < 2*sm^2-sp^2 ->
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      -((2*sm^2-sp^2)/(2*sp^2))*(xi+2*sm*tau/(2*sm^2-sp^2))^2 + tau^2/(2*sm^2-sp^2)) /\
  (forall sp sm tau xi : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      (-(2*sm^2-sp^2)/(2*sp^2))*xi^2 - 2*sm*tau*xi/sp^2 - tau^2/sp^2 /\
    0 <= -(2*sm^2-sp^2)/(2*sp^2))) /\
  ((forall (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
    sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k))) /\
    (forall (Q : nat) (wq : Vec) (z zNew : nat -> Vec) (i k : nat),
       let dz := fun q r => zNew q r - z q r in
       let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
       let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
       let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
       let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
       let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
       let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
       (sumN Q (fun q => wq q * zNew q i) = z_bar i + dz_bar i) /\
       (sumN Q (fun q => wq q * (zNew q i - (z_bar i + dz_bar i)) *
                                 (zNew q k - (z_bar k + dz_bar k))) = M_next i k) /\
       (M_next k i = M_next i k)) /\
    (forall (B : nat) (Fobs gamma : R) (F interestNext rho : Vec),
       F 0%nat = Fobs ->
       (forall b, (b < B)%nat -> F (b+1)%nat = interestNext b + gamma * rho b * F b) ->
       F B - Fobs = sumN B (fun b => interestNext b + gamma * rho b * F b - F b)) /\
    (forall (pi mu etaPi etaMu lam Gpi : R),
       ((1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi - pi = etaPi * lam * (mu - pi) + Gpi) /\
       (etaMu * pi + (1 - etaMu) * mu - mu = etaMu * (pi - mu))) /\
    (forall (invB etaW etaPi Fcurrent actorMultiplier rho rew gamma vNext v score : R),
       (invB * etaW * Fcurrent * rho * (rew + gamma * vNext - v)) *
       (invB * etaPi * actorMultiplier * rho * (rew + gamma * vNext - v) * score) =
       invB ^ 2 * etaW * etaPi * Fcurrent * actorMultiplier * rho ^ 2 * (rew + gamma * vNext - v) ^ 2 * score) /\
    (forall (invB etaF iNext gamma rho f fNext : R),
       invB * etaF * (iNext + gamma * rho * f - fNext) =
       invB * etaF * iNext + invB * etaF * gamma * rho * f - invB * etaF * fNext) /\
    (forall (Q : nat) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q) in
       let ybar := sumN Q (fun q => w q * y q) in
       sumN Q w = 1 ->
       sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) =
       sumN Q (fun q => w q * (x q * y q)) - xbar * ybar)) /\
  ((forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : R)
  (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat -> 0 < F_star -> 0 < c_star ->
  let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
  let Z_norm    := sumN Q omega_raw in
  let w_R_q     := fun q => omega_raw q / Z_norm in
  let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
  let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
  let K_L       := gram_from_Phi N inv_N Phi in
  let K_R       := gram_from_Phi N inv_N Psi in
  (forall q, 0 < omega_raw q /\ omega_raw q <= 1) /\
  (0 < Z_norm /\ sumN Q w_R_q = 1) /\
  (0 < 1 - sumN Q (fun q => (w_R_q q)^2)) /\
  (frob_inner N P1 P2 =
   sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
     sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) /\
    (forall (population nodes lo xLo xHi : R),
       let level := Rmax (95 / 100) (1 - ln 2 / population) in
       let frac := (nodes - 1) * level - lo in
       0 < population -> 0 <= frac -> frac <= 1 -> xLo <= xHi ->
       (95 / 100 <= level) /\ (level <= 1) /\
       (xLo + frac * (xHi - xLo) = (1 - frac) * xLo + frac * xHi) /\
       (xLo <= xLo + frac * (xHi - xLo)) /\ (xLo + frac * (xHi - xLo) <= xHi)) /\
    (forall (S_cnt : nat) (Kphi : Mat) (cw : Vec),
       let quadratic := sumN S_cnt (fun r => sumN S_cnt (fun s => cw r * Kphi r s * cw s)) in
       let cwNorm := sqrt (Rmax quadratic 0) in
       (cwNorm ^ 2 = Rmax quadratic 0) /\
       (0 <= quadratic -> cwNorm ^ 2 = quadratic)) /\
    (forall (threshold : R), pos_part_R (0 / threshold - 1) = 0) /\
    (forall (x t h eps : R),
       0 < x -> 0 < eps -> 0 < t -> 2*t < x -> 2*t < eps*x ->
       let weight := 1 / (1 + (pos_part_R (x/t - 1))^2 + h^2) in
       (0 < weight) /\ (weight < eps)) /\
    (forall (x t : R), 0 <= t -> 0 <= x -> x <= t -> pos_part_R (x/t - 1) = 0) /\
    (forall (Q : nat) (level : R) (belowF belowC raw_q : Vec),
       let count := sumN Q (fun _ => 1) in
       let Z := sumN Q raw_q in
       4 <= count -> 95/100 <= level ->
       (count-1)*level < sumN Q belowF -> (count-1)*level < sumN Q belowC ->
       (forall q, (q < Q)%nat -> belowF q + belowC q - 1 <= raw_q q) ->
       (forall q, (q < Q)%nat -> 0 <= raw_q q) -> (forall q, (q < Q)%nat -> raw_q q <= 1) ->
       (1 < Z) /\ (0 < 1 - sumN Q (fun q => (raw_q q / Z)^2))) /\
    (forall (Q i : nat) (raw_q : Vec),
       let Z := sumN Q raw_q in
       let w := fun q => raw_q q / Z in
       (forall q, (q < Q)%nat -> 0 <= raw_q q) -> (i < Q)%nat -> 0 < raw_q i -> raw_q i < Z ->
       (0 < Z) /\ (sumN Q w = 1) /\ (0 < 1 - sumN Q (fun q => (w q)^2))) /\
    (forall (Q : nat) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q) in
       let ybar := sumN Q (fun q => w q * y q) in
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       let moment := sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) / denom in
       sumN Q w = 1 -> 0 < denom ->
       (moment * denom = sumN Q (fun q => w q * x q * y q) - xbar * ybar) /\
       (moment = sumN Q (fun q => w q * (y q - ybar) * (x q - xbar)) / denom)) /\
    (forall (Q : nat) (w x : Vec) (offset : R), sumN Q w = 1 ->
       sumN Q (fun q => w q * (offset + x q)) = offset + sumN Q (fun q => w q * x q)) /\
    (forall (Q D : nat) (w a : Vec) (z : Mat),
       sumN Q (fun q => w q * sumN D (fun i => a i * z q i)) =
       sumN D (fun i => a i * sumN Q (fun q => w q * z q i))) /\
    (forall (Q D : nat) (w a b : Vec) (centered : Mat),
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       let covAB := fun i j => sumN Q (fun q => w q * centered q i * centered q j) / denom in
       let dotA := fun q => sumN D (fun i => a i * centered q i) in
       let dotB := fun q => sumN D (fun j => b j * centered q j) in
       sumN Q (fun q => w q * (dotA q * dotB q)) / denom =
       sumN D (fun i => sumN D (fun j => a i * covAB i j * b j))) /\
    (forall (S_cnt N M : nat) (Phi Psi M1 M2 : Mat),
       let P := fun (C : Mat) i j => sumN S_cnt (fun t => Psi t j * sumN S_cnt (fun s => Phi s i * C s t)) in
       let gramLeft := fun s u => sumN N (fun i => Phi s i * Phi u i) in
       let gramRight := fun t v => sumN M (fun j => Psi t j * Psi v j) in
       sumN N (fun i => sumN M (fun j => P M1 i j * P M2 i j)) =
       sumN S_cnt (fun t => sumN S_cnt (fun v =>
         gramRight t v * sumN S_cnt (fun s => sumN S_cnt (fun u => gramLeft s u * M1 s t * M2 u v))))) /\
    (forall (Q : nat) (w centerX centerY : Vec) (width : R),
       let denom := 1 - sumN Q (fun q => (w q)^2) in
       0 <= width ->
       width * (sumN Q (fun q => w q * centerX q * centerY q) / denom) =
       sumN Q (fun q => w q * (sqrt width * centerX q) * (sqrt width * centerY q)) / denom) /\
    (forall (p m gap residual : R),
       let h := 2*m^2 - p^2 in
       0 < p -> 0 < m -> 0 < h ->
       (-(residual^2)/p^2 + (residual-gap)^2/(2*m^2) =
       -(h/(2*m^2*p^2))*(residual+p^2*gap/h)^2 + gap^2/h)) /\
    (forall (p m gamma : R),
       let h := 2*m^2 - p^2 in
       0 < p -> 0 < m -> 0 < h ->
       (gamma^2*m/p^2) * (m*p/sqrt h) =
       gamma^2*m^2/(p*sqrt h)) /\
    (forall (p m gap logRatio : R),
       let h := 2*m^2 - p^2 in
       let slope := m^2-p^2 in
       let lambda2 := 2*logRatio - ln (h/p^2)/2 + gap^2/h in
       let v2 := logRatio - slope/(2*h) + gap^2*(3*h-2*slope)/(2*h^2) in
       0 < h ->
       2*v2-lambda2 = ln (h/p^2)/2 - slope/h + 2*m^2*gap^2/h^2) /\
    (forall (population rate n B : R), 0 < rate ->
       (n * B <= ln population / rate <-> n * B * rate <= ln population)) /\
    (forall (population rate n B : R), 0 < rate -> 0 < B -> 1 <= n ->
       ln population / rate < B -> ln population / rate < n * B) /\
    (forall (Q : nat) (wOld wNew z zNew : Vec),
       sumN Q (fun q => wNew q * zNew q) - sumN Q (fun q => wOld q * z q) =
       sumN Q (fun q => wOld q * (zNew q - z q)) +
       sumN Q (fun q => (wNew q - wOld q) * zNew q))) /\
  (forall (S B q : nat) (phi psi : nat -> R) (cw cp cm rho td residual cf interest nextK learnedK traceK : nat -> nat -> R)
    (ew ep em pull sigmaPi ef discount : R) (s t : nat -> nat -> nat)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (ht : forall q b, (b < B)%nat -> (t q b < S)%nat),
    let gw := fun q b => ew * (traceK q b) * rho q b * td q b / (INR B) in
    let gp := fun q b => ep * (learnedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (INR B)) in
    let gm := fun (_ _ : nat) => (0 : R) in
    let lp := fun q j => (1-ep*pull)*cp q j + (ep*pull)*cm q j in
    let lm := fun q j => em*cp q j + (1-em)*cm q j in
    let gf := fun q b => ef * (interest q b + discount * rho q b * learnedK q b - nextK q b) / (INR B) in
    trackedCharge S B phi cw gw s q = trackedOld S phi cw q + trackedDraw B phi gw s q /\
    trackedCharge S B psi lp gp s q = (1-ep*pull)*trackedOld S psi cp q + (ep*pull)*trackedOld S psi cm q + trackedDraw B psi gp s q /\
    trackedCharge S B psi lm gm s q = em*trackedOld S psi cp q + (1-em)*trackedOld S psi cm q /\
    trackedCharge S B psi cf gf t q = trackedOld S psi cf q + trackedDraw B psi gf t q) /\
  (forall (S B Q : nat) (u v w : nat -> R) (x y g f : nat -> nat -> R)
    (s t : nat -> nat -> nat) (mx my mg mf : R)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat)
    (ht : forall q b, (b < B)%nat -> (t q b < S)%nat),
    let X := fun q => trackedOld S u x q - mx in
    let Y := fun q => trackedOld S v y q - my in
    let G := fun q => trackedDraw B u g s q - mg in
    let F := fun q => trackedDraw B v f t q - mf in
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q)).
Proof.
  exact (conj (@v0234_ngq_step01_markov_trace_fgf)
    (conj (@v0234_ngq_step02_dirac_and_kesten_step)
    (conj (@v0234_ngq_step03_fourier_trace_split)
    (conj (@v0234_ngq_step04_trace_36_term_expansion)
    (conj (@v0234_ngq_step05_trace_Q_parameters)
    (conj (@v0234_ngq_step06_weighted_macro_split)
    (conj (@v0234_ngq_step07_kernel_span_projection)
    (conj (@v0234_ngq_step08_functional_measure_pushforward)
    (conj (@v0234_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0234_ngq_step10_frechet_covariance_evolution)
    (conj (@v0234_ngq_step11_cramer_quenched_and_gram_isometry)
    (conj (@trackedBatch)
    (@trackedCovariance))))))))))))).
Qed.
