From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0212Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0212_step01_fgf_and_rho_identity.
Check @v0212_step02_dirac_embedding_and_td_decomp.
Check @v0212_step03_multi_iteration_fourier_split.
Check @v0212_step04_gaussian_bilinear_expansion.
Check @v0212_step05_grouped_order_parameters.
Check @v0212_step06_macro_action_three_part_split.
Check @v0212_step07_causal_saddle_reduction.
Check @v0212_step08_dual_hst_and_langevin_grouping.
Check @v0212_step09_tilted_gaussian_and_wick_moments.
Check @v0212_step10_closed_macro_evolution_and_symmetry.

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

Theorem trackedBatch (S B q : nat) (phi psi : nat -> R) (cw cp cm rho td residual cf interest nextK fixedK learnedK : nat -> nat -> R)
    (ew ep em pull sigmaPi ef discount : R) (s t : nat -> nat -> nat)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (ht : forall q b, (b < B)%nat -> (t q b < S)%nat) :
    let gw := fun q b => ew * (learnedK q b) * rho q b * td q b / (INR B) in
    let gp := fun q b => ep * (fixedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (INR B)) in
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
Theorem v0212_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4),
    E_val Omega E (fun _ => 1) = 1 ->
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
    E_val Omega E (fun _ => 1) = 1 /\
    (forall (m_pi m_mu sig_pi sig_mu xi : R),
       0 < sig_pi -> 0 < sig_mu ->
       rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
       (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
       sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur)) /\
  (forall (Fields : Type) (target : Fields) (update : Fields -> Param4)
    (test : Fields -> Param4 -> R)
    (N M B j a : nat) (s s_next : nat -> nat) (phi psi : nat -> Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : R)
    (x : Vec)
    (eta : Vec) (eta_f : R)
    (p_zero : Vec)
    (q_mu : Vec),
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
      (1 + dot M eta (psi (s b)) / sqrt (INR M)) * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((INR B) * sqrt (INR N))) * (1 + dot M eta (psi (s b)) / sqrt (INR M)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) /\
    ((eta_pi / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (1 + x (s b) / 2) * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((INR B) * sqrt (INR M))) * (1 + x (s b) / 2) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) /\
    ((eta_f / ((INR B) * sqrt (INR M))) * sumN B (fun b =>
      (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b *
        (1 + dot M eta (psi (s b)) / sqrt (INR M)) -
        (1 + dot M eta (psi (s_next b)) / sqrt (INR M))) * psi (s_next b) j) =
      sumN B (fun b => (eta_f / ((INR B) * sqrt (INR M))) *
        (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b - 1 +
          (gamma * rho b * dot M eta (psi (s b)) - dot M eta (psi (s_next b))) / sqrt (INR M)) *
        psi (s_next b) j))) /\
  (forall (L N M B : nat)
    (gamma sigPi etaW etaPi etaMu lam etaF : R)
    (X Xhat : nat -> Param4)
    (phi psi : nat -> nat -> Vec)
    (cur nxt : nat -> nat -> nat)
    (bPi bMu : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (xState : Vec)
    (interest : Mat)
    (fCur fNxt fCurHat fNxtHat : Mat),
    let cw := etaW / ((INR B) * sqrt (INR N)) in
    let cpi := etaPi / ((INR B) * sqrt (INR M)) in
    let ceta := etaF / ((INR B) * sqrt (INR M)) in
    let invM := 1 / sqrt (INR M) in
    let aux := fun (n : nat) => (
      mkAuxB (deltaVal n)
      (tauVal n)
      (delHat n)
      (tauHat n)
      (fun b => fCur n b * rho n b * deltaVal n b)
      (fun b => (1+xState (cur n b)/2) * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2))
      (fun _ => 0)) in
    let etaForce := fun (n b : nat) => interest n (nxt n b) + gamma * rho n b * fCur n b - fNxt n b in
    let zeroHat := fun (_ _ : nat) => (0 : R) in
    (sumN L (fun n => S_fourier_4sec_step_LHS N M M B gamma 0 1 cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n)
       (etaForce n) (fNxt n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((p4_pi (Xhat n)) j * (etaPi * lam * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
        - (p4_mu (Xhat n)) j * (etaMu * ((p4_pi (X n)) j - (p4_mu (X n)) j))))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1 - invM * dot M (p4_aux (X n)) (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1 - invM * dot M (p4_aux (X n)) (psi n (nxt n b)))))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (p4_pi (Xhat n)) j * ((p4_pi (X n)) j - (p4_mu (X n)) j)
        + etaMu * (p4_mu (Xhat n)) j * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fCurHat n b * dot M (p4_aux (X n)) (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fNxtHat n b * dot M (p4_aux (X n)) (psi n (nxt n b))))))) /\
  ((forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J : Vec) (K4 : Mat)
         (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (X : _) (Xhat : _),
    (forall i j : nat, K4 i j = K4 j i) ->
    (forall i j : nat, (i < N)%nat -> (j < N)%nat ->
       mat_pp KB i j = mat_pp KB j i) ->
    (forall i j : nat, (i < M)%nat -> (j < M)%nat ->
       mat_ss KB i j = mat_ss KB j i) ->
    ( (- (1 / 2)) *
        sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = (- (1 / 2)) *
        quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\ ( (- (1 / 2)) *
           dot 4%nat J (fun i : nat => sumN 4%nat (fun j : nat => K4 i j * J j))
         = (- (1 / 2)) *
           (K4 0%nat 0%nat * (J 0%nat) ^ 2
            + K4 1%nat 1%nat * (J 1%nat) ^ 2
            + K4 2%nat 2%nat * (J 2%nat) ^ 2
            + K4 3%nat 3%nat * (J 3%nat) ^ 2
            + 2 * K4 0%nat 1%nat * J 0%nat * J 1%nat
            + 2 * K4 0%nat 2%nat * J 0%nat * J 2%nat
            + 2 * K4 0%nat 3%nat * J 0%nat * J 3%nat
            + 2 * K4 1%nat 2%nat * J 1%nat * J 2%nat
            + 2 * K4 1%nat 3%nat * J 1%nat * J 3%nat
            + 2 * K4 2%nat 3%nat * J 2%nat * J 3%nat) )
    /\ ( S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi
           cmu Fmu ytau inv_sM (fun _ : nat => 0) X Xhat
         =
         S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi
           cmu Fmu ytau inv_sM (fun _ : nat => 0) X Xhat ))) /\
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
  (forall (B : nat) (sig2 gamma : R) (x feta fnext iNext rho delta Ract gOther : Vec),
    (sumN B (fun b => ((feta b) * (rho b * delta b)) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b) ^ 2)) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b)) * ((1 + x b / 2) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) * (1 + x b / 2) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (1 + x b / 2) * (feta b) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b * Ract b / sig2)) * ((1 + x b / 2) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (1 + x b / 2) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b) * (iNext b - fnext b) + (feta b) * (rho b * delta b) * gamma * rho b * feta b)) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b) + gamma * rho b * feta b * (feta b) * (rho b * delta b))) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((1 + x b / 2) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (1 + x b / 2) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (1 + x b / 2) * (rho b * delta b * Ract b / sig2))) /\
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
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * yTau * Hdt + yTau ^ 2 * Htt))) /\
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
    (forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
    dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - p4_w Xn j;
       p4_pi  := fun j => p4_pi Xnext j - p4_pi Xn j;
       p4_mu  := fun j => p4_mu Xnext j - p4_mu Xn j;
       p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
  - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
  dot4 N M D4 Xhat
    {| p4_w   := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
       p4_pi  := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
       p4_mu  := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
       p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}) /\
    (forall (piField muField piMean muMean : R),
      ((muField - piField) - (muMean - piMean)) ^ 2 =
      (piField - piMean) ^ 2 + (muField - muMean) ^ 2 -
      2 * (piField - piMean) * (muField - muMean)) /\
    (forall (sampleReward gamma vNext v vNextMean vMean gap gapMean : R),
      ((sampleReward + gamma * vNext - v) - (sampleReward + gamma * vNextMean - vMean)) * (gap - gapMean) =
      gamma * (vNext - vNextMean) * (gap - gapMean) - (v - vMean) * (gap - gapMean)) /\
    (forall (B : nat) (g h mG mH : Vec) (invB : R),
      (invB * sumN B (fun b => g b - mG b)) * (invB * sumN B (fun c => h c - mH c)) =
      invB ^ 2 * sumN B (fun b => sumN B (fun c => (g b - mG b) * (h c - mH c)))) /\
    (forall (pi mu etaPi lam Gpi : R),
      (pi + etaPi * lam * (mu - pi)) + Gpi = (1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi) /\
    (forall (pi mu etaMu : R), mu + etaMu * (pi - mu) = etaMu * pi + (1 - etaMu) * mu)) /\
  (((forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2))) /\
  ((forall sp sm m u r b x : R, 0 < sp -> 0 < sm -> 0 < r -> 0 < b -> b^2 = r^2-2*u^2 ->
    (sm^2/(sp*r)) * exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * exp (m^2/b^2)) * ((b/r) * exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) /\
  (forall r m u x : R, 0 < r -> r^2-2*u^2 <= 0 ->
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 /\ 0 <= (2*u^2-r^2)/(2*r^2))) /\
    (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 -> sig_mu <> 0 ->
  - (xi^2) / 2 + (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
  - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2) /\
    (forall {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R),
    sig_mu <> 0 ->
  let xi := fun w => - (tau / sig_mu) + (sig_pi / sig_mu) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = sig_pi * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) (fun _ => 1) = 1 /\
  E_val Omega (SN_E Omega SN) R_act = 0 /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2 - sig_pi^2) = 0) /\
    (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  h <> 0 ->
  (- (xi^2) / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
   - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + (tau^2) / h)
  /\

  (2 * 1^2 - (4 / 5)^2 = 34 / 25 /\ (2 * 1^2 - (4 / 5)^2) / 2 = 17 / 25)) /\
    (forall {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R),
    0 < sig_pi ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  0 < h ->
  let xi := fun w => - (2 * sig_mu / h) * tau + (sig_pi / sqrt h) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = - (sig_pi^2 / h) * tau + (sig_mu * sig_pi / sqrt h) * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) R_act = - (sig_pi^2 / h) * tau /\
  E_val Omega (SN_E Omega SN) (fun w => R_act w / (sig_pi^2)) = - (tau / h) /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2) =
    (sig_pi^4 / (h^2)) * (tau^2) + (sig_mu^2 * sig_pi^2) / h /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w / (sig_pi^2))^2) =
    (tau^2) / (h^2) + (sig_mu^2) / (sig_pi^2 * h)) /\
    (forall (Cdd Cdt Ctt mD mtau h Delta tau : R),
    let detC := Cdd * Ctt - Cdt^2 in
  let denom := h - 2 * Ctt in
  detC <> 0 -> h <> 0 -> denom <> 0 ->
  let Ctt_til  := (h * Ctt) / denom in
  let Cdt_til  := (h * Cdt) / denom in
  let Cdd_til  := Cdd + (2 * Cdt^2) / denom in
  let detC_til := Cdd_til * Ctt_til - Cdt_til^2 in
  let mtau_til := (h / denom) * mtau in
  let mD_til   := mD + (2 * Cdt / denom) * mtau in
  let uD := Delta - mD in
  let ut := tau - mtau in
  let uD_til := Delta - mD_til in
  let ut_til := tau - mtau_til in
  detC_til = (h / denom) * detC /\
  (- (1 / (2 * detC)) * (Ctt * uD^2 - 2 * Cdt * uD * ut + Cdd * ut^2) + (tau^2) / h =
   - (1 / (2 * detC_til)) * (Ctt_til * uD_til^2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til^2)
   + (mtau^2) / denom)) /\
    (forall {Omega : Type} (B2 : BiStdNormal Omega)
  (mD mtau s_t a_d b_d : R),
    let E := BSN_E Omega B2 in
  let Z1 := BSN_Z1 Omega B2 in
  let Z2 := BSN_Z2 Omega B2 in
  let tau   := fun w => mtau + s_t * Z1 w in
  let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
  let v_tau := s_t^2 in
  let c_Dt  := a_d * s_t in
  let v_D   := a_d^2 + b_d^2 in
  E_val Omega E Delta = mD /\
  E_val Omega E tau = mtau /\
  E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\
  E_val Omega E (fun w => (Delta w)^2) = mD^2 + v_D /\
  E_val Omega E (fun w => (Delta w)^2 * tau w) = (mD^2 + v_D) * mtau + 2 * mD * c_Dt /\
  E_val Omega E (fun w => (Delta w)^2 * (tau w)^2) =
    (mD^2 + v_D) * (mtau^2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt^2) /\
    (forall (vPi vMu covPM covMP sigPi sigMu : R),
    (2 * sigMu ^ 2 - sigPi ^ 2) - 2 * (vPi + vMu - covPM - covMP) =
    2 * sigMu ^ 2 - sigPi ^ 2 - 2 * vPi - 2 * vMu + 2 * covPM + 2 * covMP) /\
    (forall (sigPi sigMu gap residual : R),
    -(2 * sigMu ^ 2 - sigPi ^ 2) * (2 * sigMu ^ 2 * residual ^ 2 -
       sigPi ^ 2 * (residual - gap) ^ 2) =
    -((2 * sigMu ^ 2 - sigPi ^ 2) * residual + sigPi ^ 2 * gap) ^ 2 +
       2 * sigPi ^ 2 * sigMu ^ 2 * gap ^ 2)) /\
  ((forall etaPi etaMu lam x y g h : R,
    let a := (1-etaPi*lam)*x + etaPi*lam*y in
    let b := etaMu*x + (1-etaMu)*y in
    (a+g)*(b+h) = a*b + a*h + g*b + g*h /\
    (a+g)*(b+0) = a*b + g*b /\
    (a+g)^2 = a^2 + 2*a*g + g^2) /\
  (forall etaPi etaMu lam x y g mx my mg : R,
    ((1-etaPi*lam)*x+etaPi*lam*y+g) - ((1-etaPi*lam)*mx+etaPi*lam*my+mg) =
       (1-etaPi*lam)*(x-mx)+etaPi*lam*(y-my)+(g-mg) /\
    (etaMu*x+(1-etaMu)*y) - (etaMu*mx+(1-etaMu)*my) =
       etaMu*(x-mx)+(1-etaMu)*(y-my)) /\
  (forall (D Q i k : nat) (w : Vec) (L X G : Mat) (scale : R),
    let Y := Step10_push D L X in
    scale * Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
      scale * mat_mul D (mat_mul D L (Step10_moment Q w X X)) (mat_trans L) i k +
      scale * (mat_mul D L (Step10_moment Q w X G) i k +
        mat_mul D (mat_trans (Step10_moment Q w X G)) (mat_trans L) i k +
        Step10_moment Q w G G i k)) /\
  (forall (D B q i k : nat) (L X g : Mat), (0 < B)%nat ->
    let c_start := Step10_push D L X q in
    let h_step := fun b r => g b r / INR B in
    let C_B := acc_prefix B h_step in
    (c_start i + C_B i) * (c_start k + C_B k) =
      c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
      sumN B (fun b => acc_prefix b h_step i * h_step b k +
                       h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) /\
  (forall (L J : Mat),
    let A := mat_sub (mat_add L J) mat_id in
    mat_add mat_id A = mat_add L J) /\
  (forall (D i k : nat) (L J P C GG : Mat) (scale : R),
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    let T := mat_add L J in
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J)) in
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L))) in
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k) /\
  (forall (S j : nat) (P dP : Mat) (q dq p0 : Vec),
    (j < S)%nat -> sumN S dq = 0 ->
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) ->
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k)) /\
  (forall (q dq base d dd : R), q <> 0 ->
    let interest := base/q in
    let ratio := d/q in
    dq*interest + q*(-interest*dq/q) = 0 /\
    dq*ratio + q*((dd-ratio*dq)/q) = dd) /\
  (forall (B : nat) (q dq edge score W dW : Vec) (G dG : R),
    (forall b, q b <> 0) -> dW 0%nat = 0 ->
    (forall b, W (S b) = W b * q b * edge b) ->
    (forall b, dW (S b) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) ->
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b))) /\
  (forall (B R i k : nat) (p : Vec) (g : Mat), (0 < B)%nat ->
    let diag := sumN R (fun a => p a * (g a i * g a k)) in
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k))) in
    let u := fun j => sumN R (fun a => p a * g a j) in
    (forall b c : nat, (if Nat.eq_dec b c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) /\
    sumN B (fun b => sumN B (fun c => if Nat.eq_dec b c then diag else off)) / (INR B)^2 =
        diag / (INR B) + ((INR B) - 1) * (u i * u k) / (INR B)) /\
  (forall (S : nat) (p diag pair : Vec) (B meanprod : R), 0 < B ->
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod)) /\
  (forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
  (0 < B)%nat ->
  (i < D)%nat -> (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  let B_r   := INR B in
  let R_mat := mat_mul D P (mat_trans A) in
  let APA   := mat_mul D (mat_mul D A P) (mat_trans A) in
  let bbT   := mat_outer bbar bbar in
  let I_p_A := mat_add mat_id A in
  let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
    (P i k + R_mat i k + mat_trans R_mat i k
   + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k)
  /\
    (B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) /\
  (forall (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat),
  (i < D)%nat -> (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
  mat_trans P_next i k = P_next i k) /\
  (forall (S_cnt : nat) (p0 p1 : Vec)
  (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i k : nat),
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + mu0 s i * mu0 s k) +
    p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
    p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) /\
  (forall (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat),
  let P1 := span_cov S_cnt N inv_N Phi M1 in
  let P2 := span_cov S_cnt N inv_N Phi M2 in
  let K  := gram_from_Phi N inv_N Phi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
    sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
      K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))) /\
  (forall (S_cnt N : nat) (inv_N : R) (Phi Psi M1 M2 : Mat),
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) /\
  (forall (S B q : nat) (phi psi : nat -> R) (cw cp cm rho td residual cf interest nextK fixedK learnedK : nat -> nat -> R)
    (ew ep em pull sigmaPi ef discount : R) (s t : nat -> nat -> nat)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (ht : forall q b, (b < B)%nat -> (t q b < S)%nat),
    let gw := fun q b => ew * (learnedK q b) * rho q b * td q b / (INR B) in
    let gp := fun q b => ep * (fixedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (INR B)) in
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
  exact (conj (@v0212_step01_fgf_and_rho_identity)
    (conj (@v0212_step02_dirac_embedding_and_td_decomp)
    (conj (@v0212_step03_multi_iteration_fourier_split)
    (conj (@v0212_step04_gaussian_bilinear_expansion)
    (conj (@v0212_step05_grouped_order_parameters)
    (conj (@v0212_step06_macro_action_three_part_split)
    (conj (@v0212_step07_causal_saddle_reduction)
    (conj (@v0212_step08_dual_hst_and_langevin_grouping)
    (conj (@v0212_step09_tilted_gaussian_and_wick_moments)
    (conj (@v0212_step10_closed_macro_evolution_and_symmetry)
    (conj (@trackedBatch)
    (@trackedCovariance)))))))))))).
Qed.
