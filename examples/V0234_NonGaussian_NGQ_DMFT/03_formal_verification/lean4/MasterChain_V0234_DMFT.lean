import DMFTFoundations
import ActiveProof.Step01
import ActiveProof.Step02
import ActiveProof.Step03
import ActiveProof.Step04
import ActiveProof.Step05
import ActiveProof.Step06
import ActiveProof.Step07
import ActiveProof.Step08
import ActiveProof.Step09
import ActiveProof.Step10
import ActiveProof.Step11

noncomputable section
namespace V0234Cert
open DMFTFoundations

#check @V0234Cert.v0234_ngq_step01_markov_trace_fgf
#check @V0234Cert.v0234_ngq_step02_dirac_and_kesten_step
#check @V0234Cert.v0234_ngq_step03_fourier_trace_split
#check @V0234Cert.v0234_ngq_step04_trace_36_term_expansion
#check @V0234Cert.v0234_ngq_step05_trace_Q_parameters
#check @V0234Cert.v0234_ngq_step06_weighted_macro_split
#check @V0234Cert.v0234_ngq_step07_kernel_span_projection
#check @V0234Cert.v0234_ngq_step08_functional_measure_pushforward
#check @V0234Cert.v0234_ngq_step09_compact_measure_pole_elimination
#check @V0234Cert.v0234_ngq_step10_frechet_covariance_evolution
#check @V0234Cert.v0234_ngq_step11_cramer_quenched_and_gram_isometry

-- A physical row is a column of the normalized feature table. Two rows
-- may refer to different sectors on the same batch and trajectory q.
def trackedCharge (S B : ℕ) (u : Vec) (x g : Mat) (s : ℕ → ℕ → ℕ) (q : ℕ) : ℝ :=
  sumN S fun j => u j * (x q j +
    sumN B (fun b => if s q b = j then g q b else 0))

def trackedOld (S : ℕ) (u : Vec) (x : Mat) (q : ℕ) : ℝ :=
  sumN S fun j => u j * x q j

def trackedDraw (B : ℕ) (u : Vec) (g : Mat) (s : ℕ → ℕ → ℕ) (q : ℕ) : ℝ :=
  sumN B fun b => u (s q b) * g q b

theorem trackedVisit (S i : ℕ) (u : Vec) (h : ℝ) (hi : i < S) :
    sumN S (fun j => u j * (if i = j then h else 0)) = u i * h := by
  rw [sumN_eq_finset_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem trackedProject (S B : ℕ) (u : Vec) (x g : Mat) (s : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (q : ℕ) :
    trackedCharge S B u x g s q = trackedOld S u x q + trackedDraw B u g s q := by
  unfold trackedCharge trackedOld trackedDraw
  simp only [mul_add, sumN_plus, ← sumN_scale_l]
  rw [sumN_comm S B]
  congr 1
  apply sumN_ext
  exact fun b hb => trackedVisit S (s q b) u (g q b) (hs q b hb)

-- L acts on two old rows. The offsets obey the same two-by-two map.
theorem trackedLinear (S : ℕ) (u : Vec) (x y : Mat) (a b : ℝ) (q : ℕ) :
    trackedOld S u (fun r j => a*x r j + b*y r j) q =
      a*trackedOld S u x q + b*trackedOld S u y q := by
  unfold trackedOld
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_plus]
  apply sumN_ext
  intros
  ring

-- x and y are rows after the deterministic map. The marks g and f
-- include their step sizes and the batch divisor. The four centers are
-- the corresponding projected means, with arbitrary common weight w.
theorem trackedCovariance (S B Q : ℕ) (u v w : Vec) (x y g f : Mat)
    (s t : ℕ → ℕ → ℕ) (mx my mg mf : ℝ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S) :
    let X := fun q => trackedOld S u x q - mx
    let Y := fun q => trackedOld S v y q - my
    let G := fun q => trackedDraw B u g s q - mg
    let F := fun q => trackedDraw B v f t q - mf
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q) := by
  dsimp only
  rw [← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext
  intro q _
  rw [trackedProject S B u x g s hs, trackedProject S B v y f t ht]
  ring

theorem trackedBatch (S B q : ℕ) (phi psi : Vec) (cw cp cm rho td residual cf interest nextK learnedK traceK : Mat)
    (ew ep em pull sigmaPi ef discount : ℝ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S) :
    let gw := fun q b => ew * (traceK q b) * rho q b * td q b / (B : ℝ)
    let gp := fun q b => ep * (learnedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (B : ℝ))
    let gm := fun (_ _ : ℕ) => (0 : ℝ)
    let lp := fun q j => (1-ep*pull)*cp q j + (ep*pull)*cm q j
    let lm := fun q j => em*cp q j + (1-em)*cm q j
    let gf := fun q b => ef * (interest q b + discount * rho q b * learnedK q b - nextK q b) / (B : ℝ)
    trackedCharge S B phi cw gw s q = trackedOld S phi cw q + trackedDraw B phi gw s q ∧
    trackedCharge S B psi lp gp s q = (1-ep*pull)*trackedOld S psi cp q + (ep*pull)*trackedOld S psi cm q + trackedDraw B psi gp s q ∧
    trackedCharge S B psi lm gm s q = em*trackedOld S psi cp q + (1-em)*trackedOld S psi cm q ∧
    trackedCharge S B psi cf gf t q = trackedOld S psi cf q + trackedDraw B psi gf t q
    := by
  dsimp only
  refine ⟨trackedProject S B phi cw _ s hs q, ?_, ?_, trackedProject S B psi cf _ t ht q⟩
  · rw [trackedProject _ _ _ _ _ _ hs, trackedLinear]
  · rw [trackedProject _ _ _ _ _ _ hs, trackedLinear]
    simp only [trackedDraw, mul_zero, sumN_zero, add_zero]
set_option maxHeartbeats 2000000 in
theorem v0234_complete_dmft_derivation_certified :
    ((∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu m_mu m_pi a : ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    step01_rhoD sig_pi sig_mu (a - m_pi) (m_mu - m_pi) =
      (sig_mu / sig_pi) *
        (Real.exp (-((a - m_pi) ^ 2) / (2 * sig_pi ^ 2)) *
         Real.exp (((a - m_mu) ^ 2) / (2 * sig_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi)) ∧
    (∀ (Fields : Type) (target : Fields) (update : Fields → Param4)
    (test : Fields → Param4 → ℝ)
    (N M B j a : ℕ) (s s_next : ℕ → ℕ) (phi psi : ℕ → Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : ℝ)
    (eta : Vec) (eta_f : ℝ)
    (p_zero : Vec)
    (q_mu : Vec)
    (F : Vec) (c_i c_j u_i u_j v_i v_j : ℝ),
      (dirac_eval target (fun y => dirac_eval (update y) (fun z => test y z)) =
      test target (update target)) ∧
    ((sampleReward a + gamma * proj_V N phi w (s_next a) - proj_V N phi w (s a)) =
      sampleReward a + (gamma * dot N w (phi (s_next a)) - dot N w (phi (s a))) / Real.sqrt (N : ℝ)) ∧
    ((b_mu + dot M theta_mu (psi (s a)) / Real.sqrt (M : ℝ)) -
      (b_pi + dot M theta_pi (psi (s a)) / Real.sqrt (M : ℝ)) =
      b_mu - b_pi + (dot M theta_mu (psi (s a)) - dot M theta_pi (psi (s a))) / Real.sqrt (M : ℝ)) ∧
    (theta_mu j + eta_mu * (theta_pi j - theta_mu j) =
      eta_mu * theta_pi j + (1 - eta_mu) * theta_mu j) ∧
    (theta_pi j - eta_pi * lam * (theta_pi j - theta_mu j) =
      (1 - eta_pi * lam) * theta_pi j + eta_pi * lam * theta_mu j) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B (fun b =>
      F b * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * F b * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b =>
      (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b =>
      (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b *
        (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) -
        (1 + dot M eta (psi (s_next b)) / Real.sqrt (M : ℝ))) * psi (s_next b) j) =
      sumN B (fun b => (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b - 1 +
          (gamma * rho b * dot M eta (psi (s b)) - dot M eta (psi (s_next b))) / Real.sqrt (M : ℝ)) *
        psi (s_next b) j)) ∧
    (((((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) ^ 2 =
      ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) ^ 2 +
      2 * gamma * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) * rho a * F a + gamma ^ 2 * rho a ^ 2 * F a ^ 2) ∧
     ((c_i + u_i + v_i * F a) * (((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) =
       (c_i + u_i) * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) +
       ((c_i + u_i) * gamma * rho a + v_i * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a))) * F a +
       (v_i * gamma * rho a) * F a ^ 2) ∧
     ((c_i + u_i + v_i * F a) * (c_j + u_j + v_j * F a) =
       (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F a +
       (v_i * v_j) * F a ^ 2))) ∧
    (∀ (L N M B : ℕ)
    (gamma sigPi etaW etaPi etaMu lam etaF : ℝ)
    (X Xhat : ℕ → Param4)
    (phi psi : ℕ → ℕ → Vec)
    (cur nxt : ℕ → ℕ → ℕ)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (traceIn Fhat : Mat)
    (nodeF nodeHat : Mat),
      let cw := etaW / ((B : ℝ) * Real.sqrt (N : ℝ));
    let cpi := etaPi / ((B : ℝ) * Real.sqrt (M : ℝ));
    let ceta := etaF / ((B : ℝ) * Real.sqrt (M : ℝ));
    let invM := 1 / Real.sqrt (M : ℝ);
    let fCur := fun (n b : ℕ) => nodeF n b;
    let fNxt := fun (n b : ℕ) => nodeF n (b+1);
    let traceF := fun (n b : ℕ) => if b = 0 then (if n = 0 then interest n (cur n 0) else traceIn (n-1) B) else traceIn n b;
    let aux := fun (n : ℕ) => (
      ⟨(deltaVal n),
      (tauVal n),
      (delHat n),
      (tauHat n),
      (fun b => traceF n b * rho n b * deltaVal n b),
      (fun b => fCur n b * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2)),
      (fun _ => 0)⟩ : AuxFieldsB);
    let etaForce := fun (n b : ℕ) => interest n (nxt n b) + gamma * rho n b * fCur n b - fNxt n b;
    let zeroHat := fun (_ _ : ℕ) => (0 : ℝ);
    (sumN L (fun n => S_fourier_4sec_step_LHS N M M B gamma 0 1 cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (X (n+1)) (Xhat n) (zero_sources4 n) (aux n)
       (etaForce n) (fNxt n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((Xhat n).p4_pi j * (etaPi * lam * ((X n).p4_mu j - (X n).p4_pi j)))
        - (Xhat n).p4_mu j * (etaMu * ((X n).p4_pi j - (X n).p4_mu j))))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (n+1) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN (B+1) (fun b =>
        nodeHat n b * (nodeF n b - 1 - invM * dot M (X n).p4_aux (psi n (if b = 0 then cur n 0 else nxt n (b-1))))))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * (traceF n (b+1) - interest n (nxt n b) - gamma * rho n b * traceF n b)))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (n+1)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (Xhat n).p4_pi j * ((X n).p4_pi j - (X n).p4_mu j)
        + etaMu * (Xhat n).p4_mu j * ((X n).p4_mu j - (X n).p4_pi j)))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (n+1) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN (B+1) (fun b =>
        nodeHat n b * (nodeF n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * traceF n (b+1) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN (B+1) (fun b =>
        -(invM * nodeHat n b * dot M (X n).p4_aux (psi n (if b = 0 then cur n 0 else nxt n (b-1)))))))) ∧
    ((∀ (Pphi Ppsi N M A C : ℕ) (Lphi Lpsi Jphi Jpsi : Mat),
      Real.exp (step04_cfLog Pphi N A Lphi Jphi) * Real.exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
      Real.exp (-(1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                          step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) ∧
    (∀ (P Rk p q : ℕ) (L : Mat) (x : Vec),
      (∀ s, L s 0 = 1) → (∀ s, L s 1 = x s) →
      mat_mul_gram P (Rk+2) L p q =
        1 + x p * x q + sumN Rk (fun k => L p (k+2) * L q (k+2))) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      (fun _ : ℕ => (0 : ℝ)) X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      (fun _ : ℕ => (0 : ℝ)) X Xhat)) ∧
    ((∀ (P W D E B : ℕ) (K alpha beta X Xhat : Mat),
      0 < B → (∀ p q, K p q = K q p) →
      -(1/2) * step05_bil P W K
        (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat))
        (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat)) =
      -(1/2) * step05_op P W D D K alpha alpha X X
      - step05_op P W E D K beta alpha Xhat X
      - ((B:ℝ) / 2) * (step05_op P W E E K beta beta Xhat Xhat / (B:ℝ))) ∧
    (∀ (B : ℕ) (F G : Vec), 0 < B →
      (sumN B F / (B:ℝ)) * (sumN B G / (B:ℝ)) =
        sumN B (fun b => sumN B (fun c => F b * G c)) / (B:ℝ)^2) ∧
    (∀ (B : ℕ) (sig2 gamma : ℝ) (traceF feta fnext iNext rho delta Ract gOther : Vec),
      (sumN B (fun b => ((traceF b) * (rho b * delta b)) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (traceF b) ^ 2 * (rho b * delta b) ^ 2)) ∧
    (sumN B (fun b => ((traceF b) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (traceF b) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (traceF b) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) ∧
    (sumN B (fun b => ((traceF b) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (traceF b) * (rho b * delta b) * (iNext b - fnext b) + (traceF b) * (rho b * delta b) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((traceF b) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (traceF b) * (rho b * delta b) + gamma * rho b * feta b * (traceF b) * (rho b * delta b))) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) ∧
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0)))) ∧
    (∀ (P : ℕ) (A M D : Mat) (B H U Q h u d LH LU LQ : ℝ)
  (hH : H = h) (hU : U = u) (hQ : B * Q = sumN P (fun p => sumN P (D p))),
      B*(LH*H/2+LU*U+LQ*Q/2) - B*(LH*h/2+LU*u+Q*d/2) +
    sumN P (fun p => (-H/2) * sumN P (A p) + (-U) * sumN P (M p)
                     + (-LQ/2) * sumN P (D p)) =
    sumN P (fun p => (-h/2) * sumN P (A p) + (-u/2) * sumN P (M p)
                     + (-u/2) * sumN P (fun q => M q p)
                     + (-d/2) * sumN P (D p))) ∧
    (∀ (A I : ℕ)
    (tA tI : ℕ → ℕ)
    (LU U : Mat)
    (Hpath Qpath LHpath LQpath : Mat)
    (N M S_cnt s : ℕ)
    (Phi Psi : Mat)
    (cW cPi cMu cEta : Vec)
    (bPi bMu B : ℝ)
    (hObs uObs dObs Caa Cba Cbb : ℝ)
    (h0 u0 q0 lh lu lq dh du dq dlh dlu dlq t : ℝ)
    (hu : ∀ a i, tI i ≤ tA a → U a i = 0)
    (hl : ∀ a i, tA a < tI i → LU a i = 0)
    (hh : ∀ i j, LHpath i j = 0)
    (hq : ∀ a b, LQpath a b = 0),
      ((B * (lh * (h0+t*dh) / 2 + lu * (u0+t*du) + lq * (q0+t*dq) / 2)
     - B * (lh * hObs / 2 + lu * uObs + (q0+t*dq) * dObs / 2)
     - ((h0+t*dh) * Caa / 2 + (u0+t*du) * Cba + lq * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dh * (B * lh - Caa) / 2 + du * (B * lu - Cba) + dq * B * (lq - dObs) / 2)) ∧
    ((B * ((lh+t*dlh) * h0 / 2 + (lu+t*dlu) * u0 + (lq+t*dlq) * q0 / 2)
     - B * ((lh+t*dlh) * hObs / 2 + (lu+t*dlu) * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + (lq+t*dlq) * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dlh * B * (h0 - hObs) / 2 + dlu * B * (u0 - uObs) + dlq * (B * q0 - Cbb) / 2)) ∧
    (sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0) ∧
    (B * (sumN I (fun i => sumN I (fun j => LHpath i j * Hpath i j)) / 2 +
      sumN A (fun a => sumN I (fun i => LU a i * U a i)) +
      sumN A (fun a => sumN A (fun b => LQpath a b * Qpath a b)) / 2) = 0) ∧
    (0 + (1 / Real.sqrt (N : ℝ)) * sumN N (fun j => Phi s j *
       ((1 / Real.sqrt (N : ℝ)) * sumN S_cnt (fun u => Phi u j * cW u))) =
     0 + sumN S_cnt (fun u => gram_from_Phi N ((1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))) Phi s u * cW u)) ∧
    (bPi + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cPi u))) =
     bPi + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cPi u)) ∧
    (bMu + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cMu u))) =
     bMu + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cMu u)) ∧
    (1 + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cEta u))) =
     1 + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cEta u))) ∧
    ((∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD   := ( Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (-(1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                 - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
     - (1 / 2) * (uD * aD + utau * atau) =
     -(1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
     -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (∀ (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (∀ (interestNext gamma rho F : ℝ),
       (interestNext + gamma * rho * F) ^ 2 =
       interestNext ^ 2 + 2 * interestNext * gamma * rho * F + (gamma * rho) ^ 2 * F ^ 2) ∧
    (∀ (iNext iAfter gamma rhoCurrent rhoNext F : ℝ),
       iAfter + gamma * rhoNext * (iNext + gamma * rhoCurrent * F) =
       iAfter + gamma * rhoNext * iNext + gamma ^ 2 * rhoNext * rhoCurrent * F)) ∧
    (((∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2))) ∧
  (∀ xi tau : ℝ,
    rho_from_densities 0 tau (4/5) 1 (tau+xi) =
      (5/4)*Real.exp (xi^2/2 - (25/32)*(xi+tau)^2)) ∧
  (∀ xi tau : ℝ,
    xi^2/2 - (25/32)*(xi+tau)^2 =
      -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2) ∧
  (∀ (Q : ℕ) (wq xi tau : ℕ → ℝ) (Btau : ℝ),
    sumN Q wq = 1 →
    (∀ q, q < Q → 0 ≤ wq q) →
    (∀ q, q < Q → |tau q| ≤ Btau) →
    sumN Q (fun q => wq q * ((5/4)*Real.exp ((xi q)^2/2 - (25/32)*(xi q+tau q)^2))) ≤
      (5/4)*Real.exp ((25/18)*Btau^2)) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 0 < sm^2-sp^2 →
    xi^2/2 - (tau+sm*xi)^2/(2*sp^2) =
      -((sm^2-sp^2)/(2*sp^2))*(xi+sm*tau/(sm^2-sp^2))^2 + tau^2/(2*(sm^2-sp^2))) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 0 < 2*sm^2-sp^2 →
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      -((2*sm^2-sp^2)/(2*sp^2))*(xi+2*sm*tau/(2*sm^2-sp^2))^2 + tau^2/(2*sm^2-sp^2)) ∧
  (∀ sp sm tau xi : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    2*(xi^2/2 - (tau+sm*xi)^2/(2*sp^2)) - xi^2/2 =
      (-(2*sm^2-sp^2)/(2*sp^2))*xi^2 - 2*sm*tau*xi/sp^2 - tau^2/sp^2 ∧
    0 ≤ -(2*sm^2-sp^2)/(2*sp^2))) ∧
    ((∀ (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (∀ (Q : ℕ) (wq : Vec) (z zNew : ℕ → Vec) (i k : ℕ),
       let dz := fun q r => zNew q r - z q r;
       let z_bar := fun r => sumN Q (fun q => wq q * z q r);
       let dz_bar := fun r => sumN Q (fun q => wq q * dz q r);
       let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s));
       let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s));
       let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s));
       let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s;
       (sumN Q (fun q => wq q * zNew q i) = z_bar i + dz_bar i) ∧
       (sumN Q (fun q => wq q * (zNew q i - (z_bar i + dz_bar i)) *
                                 (zNew q k - (z_bar k + dz_bar k))) = M_next i k) ∧
       (M_next k i = M_next i k)) ∧
    (∀ (B : ℕ) (Fobs gamma : ℝ) (F interestNext rho : Vec),
       F 0 = Fobs →
       (∀ b, (b < B) → F (b+1) = interestNext b + gamma * rho b * F b) →
       F B - Fobs = sumN B (fun b => interestNext b + gamma * rho b * F b - F b)) ∧
    (∀ (pi mu etaPi etaMu lam Gpi : ℝ),
       ((1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi - pi = etaPi * lam * (mu - pi) + Gpi) ∧
       (etaMu * pi + (1 - etaMu) * mu - mu = etaMu * (pi - mu))) ∧
    (∀ (invB etaW etaPi Fcurrent actorMultiplier rho rew gamma vNext v score : ℝ),
       (invB * etaW * Fcurrent * rho * (rew + gamma * vNext - v)) *
       (invB * etaPi * actorMultiplier * rho * (rew + gamma * vNext - v) * score) =
       invB ^ 2 * etaW * etaPi * Fcurrent * actorMultiplier * rho ^ 2 * (rew + gamma * vNext - v) ^ 2 * score) ∧
    (∀ (invB etaF iNext gamma rho f fNext : ℝ),
       invB * etaF * (iNext + gamma * rho * f - fNext) =
       invB * etaF * iNext + invB * etaF * gamma * rho * f - invB * etaF * fNext) ∧
    (∀ (Q : ℕ) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q);
       let ybar := sumN Q (fun q => w q * y q);
       sumN Q w = 1 →
       sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) =
       sumN Q (fun q => w q * (x q * y q)) - xbar * ybar)) ∧
    ((∀ (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q), 0 < F_star → 0 < c_star →
      let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm    := sumN Q omega_raw
    let w_R_q     := fun q => omega_raw q / Z_norm
    let P1        := span_cov_rect_base S_cnt N inv_N Phi Psi M1
    let P2        := span_cov_rect_base S_cnt N inv_N Phi Psi M2
    let K_L       := gram_from_Phi N inv_N Phi
    let K_R       := gram_from_Phi N inv_N Psi
    (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    (frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) ∧
    (∀ (population nodes lo xLo xHi : ℝ),
       let level := max (95 / 100) (1 - Real.log 2 / population);
       let frac := (nodes - 1) * level - lo;
       0 < population → 0 ≤ frac → frac ≤ 1 → xLo ≤ xHi →
       (95 / 100 ≤ level) ∧ (level ≤ 1) ∧
       (xLo + frac * (xHi - xLo) = (1 - frac) * xLo + frac * xHi) ∧
       (xLo ≤ xLo + frac * (xHi - xLo)) ∧ (xLo + frac * (xHi - xLo) ≤ xHi)) ∧
    (∀ (S_cnt : ℕ) (Kphi : Mat) (cw : Vec),
       let quadratic := sumN S_cnt (fun r => sumN S_cnt (fun s => cw r * Kphi r s * cw s));
       let cwNorm := Real.sqrt (max quadratic 0);
       (cwNorm ^ 2 = max quadratic 0) ∧
       (0 ≤ quadratic → cwNorm ^ 2 = quadratic)) ∧
    (∀ (threshold : ℝ), pos_part_R (0 / threshold - 1) = 0) ∧
    (∀ (x t h eps : ℝ),
       0 < x → 0 < eps → 0 < t → 2*t < x → 2*t < eps*x →
       let weight := 1 / (1 + (pos_part_R (x/t - 1))^2 + h^2);
       (0 < weight) ∧ (weight < eps)) ∧
    (∀ (x t : ℝ), 0 ≤ t → 0 ≤ x → x ≤ t → pos_part_R (x/t - 1) = 0) ∧
    (∀ (Q : ℕ) (level : ℝ) (belowF belowC raw_q : Vec),
       let count := sumN Q (fun _ => 1);
       let Z := sumN Q raw_q;
       4 ≤ count → 95/100 ≤ level →
       (count-1)*level < sumN Q belowF → (count-1)*level < sumN Q belowC →
       (∀ q, (q < Q) → belowF q + belowC q - 1 ≤ raw_q q) →
       (∀ q, (q < Q) → 0 ≤ raw_q q) → (∀ q, (q < Q) → raw_q q ≤ 1) →
       (1 < Z) ∧ (0 < 1 - sumN Q (fun q => (raw_q q / Z)^2))) ∧
    (∀ (Q i : ℕ) (raw_q : Vec),
       let Z := sumN Q raw_q;
       let w := fun q => raw_q q / Z;
       (∀ q, (q < Q) → 0 ≤ raw_q q) → (i < Q) → 0 < raw_q i → raw_q i < Z →
       (0 < Z) ∧ (sumN Q w = 1) ∧ (0 < 1 - sumN Q (fun q => (w q)^2))) ∧
    (∀ (Q : ℕ) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q);
       let ybar := sumN Q (fun q => w q * y q);
       let denom := 1 - sumN Q (fun q => (w q)^2);
       let moment := sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) / denom;
       sumN Q w = 1 → 0 < denom →
       (moment * denom = sumN Q (fun q => w q * x q * y q) - xbar * ybar) ∧
       (moment = sumN Q (fun q => w q * (y q - ybar) * (x q - xbar)) / denom)) ∧
    (∀ (Q : ℕ) (w x : Vec) (offset : ℝ), sumN Q w = 1 →
       sumN Q (fun q => w q * (offset + x q)) = offset + sumN Q (fun q => w q * x q)) ∧
    (∀ (Q D : ℕ) (w a : Vec) (z : Mat),
       sumN Q (fun q => w q * sumN D (fun i => a i * z q i)) =
       sumN D (fun i => a i * sumN Q (fun q => w q * z q i))) ∧
    (∀ (Q D : ℕ) (w a b : Vec) (centered : Mat),
       let denom := 1 - sumN Q (fun q => (w q)^2);
       let covAB := fun i j => sumN Q (fun q => w q * centered q i * centered q j) / denom;
       let dotA := fun q => sumN D (fun i => a i * centered q i);
       let dotB := fun q => sumN D (fun j => b j * centered q j);
       sumN Q (fun q => w q * (dotA q * dotB q)) / denom =
       sumN D (fun i => sumN D (fun j => a i * covAB i j * b j))) ∧
    (∀ (S_cnt N M : ℕ) (Phi Psi M1 M2 : Mat),
       let P := fun (C : Mat) i j => sumN S_cnt (fun t => Psi t j * sumN S_cnt (fun s => Phi s i * C s t));
       let gramLeft := fun s u => sumN N (fun i => Phi s i * Phi u i);
       let gramRight := fun t v => sumN M (fun j => Psi t j * Psi v j);
       sumN N (fun i => sumN M (fun j => P M1 i j * P M2 i j)) =
       sumN S_cnt (fun t => sumN S_cnt (fun v =>
         gramRight t v * sumN S_cnt (fun s => sumN S_cnt (fun u => gramLeft s u * M1 s t * M2 u v))))) ∧
    (∀ (Q : ℕ) (w centerX centerY : Vec) (width : ℝ),
       let denom := 1 - sumN Q (fun q => (w q)^2);
       0 ≤ width →
       width * (sumN Q (fun q => w q * centerX q * centerY q) / denom) =
       sumN Q (fun q => w q * (Real.sqrt width * centerX q) * (Real.sqrt width * centerY q)) / denom) ∧
    (∀ (p m gap residual : ℝ),
       let h := 2*m^2 - p^2;
       0 < p → 0 < m → 0 < h →
       (-(residual^2)/p^2 + (residual-gap)^2/(2*m^2) =
       -(h/(2*m^2*p^2))*(residual+p^2*gap/h)^2 + gap^2/h)) ∧
    (∀ (p m gamma : ℝ),
       let h := 2*m^2 - p^2;
       0 < p → 0 < m → 0 < h →
       (gamma^2*m/p^2) * (m*p/Real.sqrt h) =
       gamma^2*m^2/(p*Real.sqrt h)) ∧
    (∀ (p m gap logRatio : ℝ),
       let h := 2*m^2 - p^2;
       let slope := m^2-p^2;
       let lambda2 := 2*logRatio - Real.log (h/p^2)/2 + gap^2/h;
       let v2 := logRatio - slope/(2*h) + gap^2*(3*h-2*slope)/(2*h^2);
       0 < h →
       2*v2-lambda2 = Real.log (h/p^2)/2 - slope/h + 2*m^2*gap^2/h^2) ∧
    (∀ (population rate n B : ℝ), 0 < rate →
       (n * B ≤ Real.log population / rate ↔ n * B * rate ≤ Real.log population)) ∧
    (∀ (population rate n B : ℝ), 0 < rate → 0 < B → 1 ≤ n →
       Real.log population / rate < B → Real.log population / rate < n * B) ∧
    (∀ (Q : ℕ) (wOld wNew z zNew : Vec),
       sumN Q (fun q => wNew q * zNew q) - sumN Q (fun q => wOld q * z q) =
       sumN Q (fun q => wOld q * (zNew q - z q)) +
       sumN Q (fun q => (wNew q - wOld q) * zNew q))) ∧
    (∀ (S B q : ℕ) (phi psi : Vec) (cw cp cm rho td residual cf interest nextK learnedK traceK : Mat)
    (ew ep em pull sigmaPi ef discount : ℝ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S),
      let gw := fun q b => ew * (traceK q b) * rho q b * td q b / (B : ℝ)
    let gp := fun q b => ep * (learnedK q b) * rho q b * td q b * residual q b / (sigmaPi^2 * (B : ℝ))
    let gm := fun (_ _ : ℕ) => (0 : ℝ)
    let lp := fun q j => (1-ep*pull)*cp q j + (ep*pull)*cm q j
    let lm := fun q j => em*cp q j + (1-em)*cm q j
    let gf := fun q b => ef * (interest q b + discount * rho q b * learnedK q b - nextK q b) / (B : ℝ)
    trackedCharge S B phi cw gw s q = trackedOld S phi cw q + trackedDraw B phi gw s q ∧
    trackedCharge S B psi lp gp s q = (1-ep*pull)*trackedOld S psi cp q + (ep*pull)*trackedOld S psi cm q + trackedDraw B psi gp s q ∧
    trackedCharge S B psi lm gm s q = em*trackedOld S psi cp q + (1-em)*trackedOld S psi cm q ∧
    trackedCharge S B psi cf gf t q = trackedOld S psi cf q + trackedDraw B psi gf t q) ∧
    (∀ (S B Q : ℕ) (u v w : Vec) (x y g f : Mat)
    (s t : ℕ → ℕ → ℕ) (mx my mg mf : ℝ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S),
      let X := fun q => trackedOld S u x q - mx
    let Y := fun q => trackedOld S v y q - my
    let G := fun q => trackedDraw B u g s q - mg
    let F := fun q => trackedDraw B v f t q - mf
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q)) := by
  exact ⟨v0234_ngq_step01_markov_trace_fgf,
          v0234_ngq_step02_dirac_and_kesten_step,
          v0234_ngq_step03_fourier_trace_split,
          v0234_ngq_step04_trace_36_term_expansion,
          v0234_ngq_step05_trace_Q_parameters,
          v0234_ngq_step06_weighted_macro_split,
          v0234_ngq_step07_kernel_span_projection,
          v0234_ngq_step08_functional_measure_pushforward,
          v0234_ngq_step09_compact_measure_pole_elimination,
          v0234_ngq_step10_frechet_covariance_evolution,
          v0234_ngq_step11_cramer_quenched_and_gram_isometry,
          trackedBatch,
          trackedCovariance⟩

end V0234Cert
