import DMFTFoundations

noncomputable section

namespace V0086Cert

open DMFTFoundations

theorem v0086_ngq_step10_frechet_covariance_evolution
    (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ) :
    let z_bar := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
    let Sig_zz := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
    let C_ng := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
    let Sig_dd := fun r s =>
      sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
    let M_next := fun r s =>
      Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
    (sumN Q (fun q =>
      wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
        ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
    (M_next k i = M_next i k) := by
  exact eq47_ngq_frechet_mean_and_symmetric_covariance_evolution Q wq z dz i k

end V0086Cert

end
