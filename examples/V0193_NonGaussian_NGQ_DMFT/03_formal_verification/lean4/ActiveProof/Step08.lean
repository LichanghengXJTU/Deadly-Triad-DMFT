import DMFTFoundations

noncomputable section

namespace V0193Cert

open DMFTFoundations

def step08_z4 (N M : ℕ) (P : Param4) (phi psi : Vec) (i : ℕ) : ℝ :=
  if i = 0 then dot N P.p4_w phi
  else if i = 1 then dot M P.p4_pi psi
  else if i = 2 then dot M P.p4_mu psi
  else if i = 3 then dot M P.p4_aux psi
  else 0

theorem v0193_ngq_step08_functional_measure_pushforward
    (Q S_cnt N M : ℕ)
    (P : Param4) (phi psi : Vec)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let z : ℕ → Vec := fun q j => step08_z4 N M P phi psi j;
    Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      yD * uD + ytau * utau ∧
    (-(1 / 2)) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      (-(1 / (2 * (Hdd * Htt - Hdt ^ 2)))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z q i)) =
      sumN Q (fun q => wq q * z q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z q i * z q k))) =
      sumN Q (fun q => wq q * (z q i * z q k)) := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state (fun q j => step08_z4 N M P phi psi j) i k hw hind
  exact ⟨h17.2.1, h17.2.2, h46.1, h46.2.1, h46.2.2⟩

end V0193Cert
