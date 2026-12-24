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

noncomputable section
namespace V0214Cert
open DMFTFoundations

#check @V0214Cert.v0214_step01_fgf_and_rho_identity
#check @V0214Cert.v0214_step02_dirac_embedding_and_td_decomp
#check @V0214Cert.v0214_step03_multi_iteration_fourier_split
#check @V0214Cert.v0214_step04_gaussian_bilinear_expansion
#check @V0214Cert.v0214_step05_grouped_order_parameters
#check @V0214Cert.v0214_step06_macro_action_three_part_split
#check @V0214Cert.v0214_step07_causal_saddle_reduction
#check @V0214Cert.v0214_step08_dual_hst_and_langevin_grouping
#check @V0214Cert.v0214_step09_tilted_gaussian_and_wick_moments
#check @V0214Cert.v0214_step10_closed_macro_evolution_and_symmetry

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

theorem trackedBatch (S B q : ℕ) (phi psi : Vec) (cw cp cm rho td residual cf interest nextK learnedK : Mat)
    (ew ep em pull sigmaPi ef discount : ℝ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S) :
    let gw := fun q b => ew * (learnedK q b) * rho q b * td q b / (B : ℝ)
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
theorem v0214_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (Fields : Type) (target : Fields) (update : Fields → Param4)
    (test : Fields → Param4 → ℝ)
    (N M B j a : ℕ) (s s_next : ℕ → ℕ) (phi psi : ℕ → Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : ℝ)
    (eta : Vec) (eta_f : ℝ)
    (p_zero : Vec)
    (q_mu : Vec),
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
      (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * rho b *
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
        psi (s_next b) j))) ∧
    (∀ (L N M B : ℕ)
    (gamma sigPi etaW etaPi etaMu lam etaF : ℝ)
    (X Xhat : ℕ → Param4)
    (phi psi : ℕ → ℕ → Vec)
    (cur nxt : ℕ → ℕ → ℕ)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (action rHat : Mat)
    (fCur fNxt fCurHat fNxtHat : Mat),
      let cw := etaW / ((B : ℝ) * Real.sqrt (N : ℝ));
    let cpi := etaPi / ((B : ℝ) * Real.sqrt (M : ℝ));
    let ceta := etaF / ((B : ℝ) * Real.sqrt (M : ℝ));
    let invM := 1 / Real.sqrt (M : ℝ);
    let aux := fun (n : ℕ) => (
      ⟨(deltaVal n),
      (tauVal n),
      (delHat n),
      (tauHat n),
      (fun b => fCur n b * rho n b * deltaVal n b),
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
    + sumN L (fun n => sumN B (fun b =>
        rHat n b * (rAct n b - action n b + bPi n + invM * dot M (X n).p4_pi (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1 - invM * dot M (X n).p4_aux (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1 - invM * dot M (X n).p4_aux (psi n (nxt n b)))))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (n+1)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (Xhat n).p4_pi j * ((X n).p4_pi j - (X n).p4_mu j)
        + etaMu * (Xhat n).p4_mu j * ((X n).p4_mu j - (X n).p4_pi j)))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (n+1) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN B (fun b =>
        rHat n b * (rAct n b - action n b + bPi n)))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN B (fun b =>
        invM * rHat n b * dot M (X n).p4_pi (psi n (cur n b))))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fCurHat n b * dot M (X n).p4_aux (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fNxtHat n b * dot M (X n).p4_aux (psi n (nxt n b))))))) ∧
    ((∀ (Pphi Ppsi N M A C : ℕ) (Lphi Lpsi Jphi Jpsi : Mat),
      Real.exp (step04_cfLog Pphi N A Lphi Jphi) * Real.exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
      Real.exp (-(1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                          step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) ∧
    (∀ (P Rk p q : ℕ) (L : Mat) (x : Vec),
      (∀ s, L s 0 = 1) → (∀ s, L s 1 = x s) →
      mat_mul_gram P (Rk+2) L p q =
        1 + x p * x q + sumN Rk (fun k => L p (k+2) * L q (k+2))) ∧
    (∀ (D K_dim N M : ℕ) (L_mat : Mat) (q : Vec)
    (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      (-(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        (fun _ => (0 : ℝ)) X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        (fun _ => (0 : ℝ)) X Xhat))) ∧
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
    (∀ (B : ℕ) (sig2 gamma : ℝ) (feta fnext iNext rho delta Ract gOther : Vec),
      (sumN B (fun b => ((feta b) * (rho b * delta b)) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b) ^ 2)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (feta b) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b) * (iNext b - fnext b) + (feta b) * (rho b * delta b) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b) + gamma * rho b * feta b * (feta b) * (rho b * delta b))) ∧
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
    (yD yTau cw cpi Fw Fpi Hdd Hdt Htt Qww Qpp Qwp LUwd LUwt LUpd LUpt : ℝ)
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
     1 + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cEta u)) ∧
    (S_collective_pair B (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) = 0) ∧
    (S_traj_single_exponent cw cpi 0 yD yTau Fw Fpi 0
      (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * yTau * Hdt + yTau ^ 2 * Htt))) ∧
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
    (∀ (N M D4 : ℕ) (Xn Xnext Xhat Drift xi_step : Param4),
      dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - Xn.p4_w j
        p4_pi  := fun j => Xnext.p4_pi j - Xn.p4_pi j
        p4_mu  := fun j => Xnext.p4_mu j - Xn.p4_mu j
        p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
    - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
    dot4 N M D4 Xhat
      { p4_w   := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j)
        p4_pi  := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j)
        p4_mu  := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j)
        p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) }) ∧
    (∀ (piField muField piMean muMean : ℝ),
      ((muField - piField) - (muMean - piMean)) ^ 2 =
      (piField - piMean) ^ 2 + (muField - muMean) ^ 2 -
      2 * (piField - piMean) * (muField - muMean)) ∧
    (∀ (sampleReward gamma vNext v vNextMean vMean gap gapMean : ℝ),
      ((sampleReward + gamma * vNext - v) - (sampleReward + gamma * vNextMean - vMean)) * (gap - gapMean) =
      gamma * (vNext - vNextMean) * (gap - gapMean) - (v - vMean) * (gap - gapMean)) ∧
    (∀ (B : ℕ) (g h mG mH : Vec) (invB : ℝ),
      (invB * sumN B (fun b => g b - mG b)) * (invB * sumN B (fun c => h c - mH c)) =
      invB ^ 2 * sumN B (fun b => sumN B (fun c => (g b - mG b) * (h c - mH c)))) ∧
    (∀ (pi mu etaPi lam Gpi : ℝ),
      (pi + etaPi * lam * (mu - pi)) + Gpi = (1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi) ∧
    (∀ (pi mu etaMu : ℝ), mu + etaMu * (pi - mu) = etaMu * pi + (1 - etaMu) * mu)) ∧
    (((∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2))) ∧
  ((∀ sp sm m u r b x : ℝ, 0 < sp → 0 < sm → 0 < r → 0 < b → b^2 = r^2-2*u^2 →
    (sm^2/(sp*r)) * Real.exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * Real.exp (m^2/b^2)) * ((b/r) * Real.exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) ∧
  (∀ r m u x : ℝ, 0 < r → r^2-2*u^2 ≤ 0 →
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 ∧ 0 ≤ (2*u^2-r^2)/(2*r^2))) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0) (hsmu : sig_mu ≠ 0),
      -(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
    -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (∀ {Omega : Type} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ) (hsmu : sig_mu ≠ 0),
      let xi := fun w => -(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = sig_pi * SN.SN_Z w) ∧
    SN.SN_E.E_val (fun _ => 1) = 1 ∧
    SN.SN_E.E_val R_act = 0 ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2 - sig_pi ^ 2) = 0) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
     -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
     (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)) ∧
    (∀ {Omega : Type} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ)
    (hspi : 0 < sig_pi) (hh : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let xi := fun w => -(2 * sig_mu / h) * tau + (sig_pi / Real.sqrt h) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = -(sig_pi ^ 2 / h) * tau + (sig_mu * sig_pi / Real.sqrt h) * SN.SN_Z w) ∧
    SN.SN_E.E_val R_act = -(sig_pi ^ 2 / h) * tau ∧
    SN.SN_E.E_val (fun w => R_act w / sig_pi ^ 2) = -(tau / h) ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2) =
      (sig_pi ^ 4 / h ^ 2) * tau ^ 2 + (sig_mu ^ 2 * sig_pi ^ 2) / h ∧
    SN.SN_E.E_val (fun w => (R_act w / sig_pi ^ 2) ^ 2) =
      tau ^ 2 / h ^ 2 + sig_mu ^ 2 / (sig_pi ^ 2 * h)) ∧
    (∀ (Cdd Cdt Ctt mD mtau h Delta tau : ℝ)
    (hdet : Cdd * Ctt - Cdt ^ 2 ≠ 0) (hh : h ≠ 0) (hden : h - 2 * Ctt ≠ 0),
      let detC := Cdd * Ctt - Cdt ^ 2
    let denom := h - 2 * Ctt
    let Ctt_til  := (h * Ctt) / denom
    let Cdt_til  := (h * Cdt) / denom
    let Cdd_til  := Cdd + (2 * Cdt ^ 2) / denom
    let detC_til := Cdd_til * Ctt_til - Cdt_til ^ 2
    let mtau_til := (h / denom) * mtau
    let mD_til   := mD + (2 * Cdt / denom) * mtau
    let uD := Delta - mD
    let ut := tau - mtau
    let uD_til := Delta - mD_til
    let ut_til := tau - mtau_til
    detC_til = (h / denom) * detC ∧
    (-(1 / (2 * detC)) * (Ctt * uD ^ 2 - 2 * Cdt * uD * ut + Cdd * ut ^ 2) + tau ^ 2 / h =
     -(1 / (2 * detC_til)) * (Ctt_til * uD_til ^ 2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til ^ 2)
     + mtau ^ 2 / denom)) ∧
    (∀ {Omega : Type} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ),
      let E := B2.BSN_E
    let Z1 := B2.BSN_Z1
    let Z2 := B2.BSN_Z2
    let tau   := fun w => mtau + s_t * Z1 w
    let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w
    let v_tau := s_t ^ 2
    let c_Dt  := a_d * s_t
    let v_D   := a_d ^ 2 + b_d ^ 2
    E.E_val Delta = mD ∧
    E.E_val tau = mtau ∧
    E.E_val (fun w => Delta w * tau w) = mD * mtau + c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D ∧
    E.E_val (fun w => (Delta w) ^ 2 * tau w) = (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
      (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2) ∧
    (∀ (vPi vMu covPM covMP sigPi sigMu : ℝ),
    (2 * sigMu ^ 2 - sigPi ^ 2) - 2 * (vPi + vMu - covPM - covMP) =
    2 * sigMu ^ 2 - sigPi ^ 2 - 2 * vPi - 2 * vMu + 2 * covPM + 2 * covMP) ∧
    (∀ (sigPi sigMu gap residual : ℝ),
    -(2 * sigMu ^ 2 - sigPi ^ 2) * (2 * sigMu ^ 2 * residual ^ 2 -
       sigPi ^ 2 * (residual - gap) ^ 2) =
    -((2 * sigMu ^ 2 - sigPi ^ 2) * residual + sigPi ^ 2 * gap) ^ 2 +
       2 * sigPi ^ 2 * sigMu ^ 2 * gap ^ 2)) ∧
    ((∀ etaPi etaMu lam x y g h : ℝ,
    let a := (1-etaPi*lam)*x + etaPi*lam*y;
    let b := etaMu*x + (1-etaMu)*y;
    (a+g)*(b+h) = a*b + a*h + g*b + g*h ∧
    (a+g)*(b+0) = a*b + g*b ∧
    (a+g)^2 = a^2 + 2*a*g + g^2) ∧
  (∀ etaPi etaMu lam x y g mx my mg : ℝ,
    ((1-etaPi*lam)*x+etaPi*lam*y+g) - ((1-etaPi*lam)*mx+etaPi*lam*my+mg) =
       (1-etaPi*lam)*(x-mx)+etaPi*lam*(y-my)+(g-mg) ∧
    (etaMu*x+(1-etaMu)*y) - (etaMu*mx+(1-etaMu)*my) =
       etaMu*(x-mx)+(1-etaMu)*(y-my)) ∧
  (∀ (D Q i k : ℕ) (w : Vec) (L X G : Mat) (scale : ℝ),
    let Y := Step10_push D L X;
    scale * Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
      scale * mat_mul D (mat_mul D L (Step10_moment Q w X X)) (mat_trans L) i k +
      scale * (mat_mul D L (Step10_moment Q w X G) i k +
        mat_mul D (mat_trans (Step10_moment Q w X G)) (mat_trans L) i k +
        Step10_moment Q w G G i k)) ∧
  (∀ (D B q i k : ℕ) (L X g : Mat), (0 < B) →
    let c_start := Step10_push D L X q;
    let h_step := fun b r => g b r / (B : ℝ);
    let C_B := acc_prefix B h_step;
    (c_start i + C_B i) * (c_start k + C_B k) =
      c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
      sumN B (fun b => acc_prefix b h_step i * h_step b k +
                       h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) ∧
  (∀ (L J : Mat),
    let A := mat_sub (mat_add L J) mat_id;
    mat_add mat_id A = mat_add L J) ∧
  (∀ (D i k : ℕ) (L J P C GG : Mat) (scale : ℝ),
    (∀ r s, (r < D) → (s < D) → P r s = P s r) →
    let T := mat_add L J;
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J));
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L)));
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k) ∧
  (∀ (S j : ℕ) (P dP : Mat) (q dq p0 : Vec),
    j < S → sumN S dq = 0 →
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) →
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k)) ∧
  (∀ (q dq base d dd : ℝ), q ≠ 0 →
    let interest := base/q
    let exact := d/q
    dq*interest + q*(-interest*dq/q) = 0 ∧
    dq*exact + q*((dd-exact*dq)/q) = dd) ∧
  (∀ (B : ℕ) (q dq edge score W dW : Vec) (G dG : ℝ),
    (∀ b, q b ≠ 0) → dW 0 = 0 →
    (∀ b, W (b+1) = W b * q b * edge b) →
    (∀ b, dW (b+1) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) →
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b))) ∧
  (∀ (B R i k : ℕ) (p : Vec) (g : Mat), 0 < B →
    let diag := sumN R (fun a => p a * (g a i * g a k))
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k)))
    let u := fun j => sumN R (fun a => p a * g a j)
    (∀ b c : ℕ, (if b = c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) ∧
    sumN B (fun b => sumN B (fun c => if b = c then diag else off)) / (B : ℝ)^2 =
        diag / (B : ℝ) + ((B : ℝ) - 1) * (u i * u k) / (B : ℝ)) ∧
  (∀ (S : ℕ) (p diag pair : Vec) (B meanprod : ℝ), 0 < B →
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod)) ∧
  (∀ (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
    (_hB : 0 < B) (_hi : i < D) (_hk : k < D)
    (_hsym : ∀ r s, r < D → s < D → P r s = P s r),
    let B_r   := (B : ℝ)
    let R_mat := mat_mul D P (mat_trans A)
    let APA   := mat_mul D (mat_mul D A P) (mat_trans A)
    let bbT   := mat_outer bbar bbar
    let I_p_A := mat_add mat_id A
    let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
    (P i k + R_mat i k + mat_trans R_mat i k
     + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
    (B = 1 →
     mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
     P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
  (∀ (D : ℕ) (P A_dyn Sigma_step : Mat) (i k : ℕ)
    (_hi : i < D) (_hk : k < D)
    (_hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (_hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r),
    let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
    mat_trans P_next i k = P_next i k) ∧
  (∀ (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (i k : ℕ)
    (_hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
    let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + mu0 s i * mu0 s k) +
      p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
    sumN S_cnt (fun s =>
      p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
      p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
  (∀ (S_cnt N : ℕ) (inv_N : ℝ) (Phi Psi M1 M2 : Mat),
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1;
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2;
    let K_L := gram_from_Phi N inv_N Phi;
    let K_R := gram_from_Phi N inv_N Psi;
    frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) ∧
    (∀ (S B q : ℕ) (phi psi : Vec) (cw cp cm rho td residual cf interest nextK learnedK : Mat)
    (ew ep em pull sigmaPi ef discount : ℝ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S),
      let gw := fun q b => ew * (learnedK q b) * rho q b * td q b / (B : ℝ)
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
  exact ⟨v0214_step01_fgf_and_rho_identity,
          v0214_step02_dirac_embedding_and_td_decomp,
          v0214_step03_multi_iteration_fourier_split,
          v0214_step04_gaussian_bilinear_expansion,
          v0214_step05_grouped_order_parameters,
          v0214_step06_macro_action_three_part_split,
          v0214_step07_causal_saddle_reduction,
          v0214_step08_dual_hst_and_langevin_grouping,
          v0214_step09_tilted_gaussian_and_wick_moments,
          v0214_step10_closed_macro_evolution_and_symmetry,
          trackedBatch,
          trackedCovariance⟩

end V0214Cert
