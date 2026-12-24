import DMFTFoundations

noncomputable section
namespace V0263Cert
open DMFTFoundations
set_option maxHeartbeats 1000000

-- Sampling T, critic learned, actor trace. Fobs is the old batch endpoint. One weight vector for both observations.
theorem v0263_ngq_step10_frechet_covariance_evolution :
    (∀ (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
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
    (∀ (B : ℕ) (Fobs interestStart gamma : ℝ) (F interestNext rho : Vec),
       F 0 = interestStart →
       (∀ b, (b < B) → F (b+1) = interestNext b + gamma * rho b * F b) →
       F B - Fobs = (interestStart - Fobs) + sumN B (fun b => interestNext b + gamma * rho b * F b - F b)) ∧
    (∀ (pi mu etaPi etaMu lam Gpi : ℝ),
       ((1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi - pi = etaPi * lam * (mu - pi) + Gpi) ∧
       (etaMu * pi + (1 - etaMu) * mu - mu = etaMu * (pi - mu))) ∧
    (∀ (invB etaW etaPi criticMultiplier Fcurrent rho rew gamma vNext v score : ℝ),
       (invB * etaW * criticMultiplier * rho * (rew + gamma * vNext - v)) *
       (invB * etaPi * Fcurrent * rho * (rew + gamma * vNext - v) * score) =
       invB ^ 2 * etaW * etaPi * criticMultiplier * Fcurrent * rho ^ 2 * (rew + gamma * vNext - v) ^ 2 * score) ∧
    (∀ (invB etaF iNext gamma rho f fNext : ℝ),
       invB * etaF * (iNext + gamma * rho * f - fNext) =
       invB * etaF * iNext + invB * etaF * gamma * rho * f - invB * etaF * fNext) ∧
    (∀ (Q : ℕ) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q);
       let ybar := sumN Q (fun q => w q * y q);
       sumN Q w = 1 →
       sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) =
       sumN Q (fun q => w q * (x q * y q)) - xbar * ybar) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq46_functional_particle_pushforward_conservation
  · intro Q wq z zNew i k
    have h : ∀ a b : ℝ, a + (b - a) = b := by intros; ring
    simpa only [h] using eq47_ngq_frechet_mean_and_symmetric_covariance_evolution Q wq z (fun q r => zNew q r - z q r) i k
  · intro B Fobs interestStart gamma F interestNext rho hs hf
    have tel : ∀ t, F t - F 0 = sumN t (fun b => F (b+1) - F b) := by
      intro t
      induction t with
      | zero => rw [sumN_zero_len]; ring
      | succ n ih => rw [sumN_succ, ← ih]; ring
    have hsum : sumN B (fun b => interestNext b + gamma * rho b * F b - F b) =
                 sumN B (fun b => F (b+1) - F b) := by
      apply sumN_ext
      intro b hb
      rw [hf b hb]
    rw [hsum, ← tel, hs]
    all_goals ring
  · intros; constructor <;> ring
  · intros; ring
  · intros; ring
  · intro Q w x y xbar ybar hs
    calc
      _ = sumN Q (fun q => w q * (x q * y q)) - sumN Q (fun q => ybar * (w q * x q)) - sumN Q (fun q => xbar * (w q * y q)) + sumN Q (fun q => (xbar * ybar) * w q) := by
        rw [← sumN_minus, ← sumN_minus, ← sumN_plus]
        apply sumN_ext; intros; ring
      _ = _ := by rw [sumN_scale_l, sumN_scale_l, sumN_scale_l, hs]; dsimp [xbar, ybar]; ring
end V0263Cert
