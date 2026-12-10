import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step02_dirac_and_kesten_step
    (rho Delta Ract sigma_pi feta phi Fcur psi inext gamma : ℝ) :
    (let Gw : ℝ := rho * Delta
     let Gpi : ℝ := rho * Delta * Ract / sigma_pi ^ 2
     let FwTrace : ℝ := feta * rho * Delta * phi
     let FpiTrace : ℝ := Fcur * rho * Delta * Ract * psi / sigma_pi ^ 2
     let FwBase : ℝ := feta * Gw * phi
     let FpiBase : ℝ := Fcur * Gpi * psi
     (FwTrace - FwBase) * FpiTrace + FwBase * (FpiTrace - FpiBase) = 0) ∧
    (let Frec : ℝ := inext + gamma * rho * Fcur
     (Frec - inext) * (Frec + inext) - 2 * gamma * rho * inext * Fcur -
       gamma ^ 2 * rho ^ 2 * Fcur ^ 2 = 0) := by
  constructor
  · dsimp only
    ring
  · dsimp only
    ring

end V0040Cert
