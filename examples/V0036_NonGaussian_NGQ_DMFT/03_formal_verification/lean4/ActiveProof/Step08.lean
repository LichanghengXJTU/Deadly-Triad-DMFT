import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

private theorem step08_hst_quadratic
    (Vww VwEta VEtaEta uw uEta : ℝ)
    (hdet : Vww * VEtaEta - VwEta * VwEta ≠ 0) :
    uw * (((VEtaEta / (Vww * VEtaEta - VwEta * VwEta)) * uw)
        + (((-VwEta) / (Vww * VEtaEta - VwEta * VwEta)) * uEta))
      + uEta * ((((-VwEta) / (Vww * VEtaEta - VwEta * VwEta)) * uw)
        + ((Vww / (Vww * VEtaEta - VwEta * VwEta)) * uEta))
    = (VEtaEta * uw * uw - 2 * VwEta * uw * uEta + Vww * uEta * uEta)
        / (Vww * VEtaEta - VwEta * VwEta) := by
  field_simp [hdet]
  ring

private theorem step08_mass_pushforward
    (Q : ℕ) (w : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hw : sumN Q w = 1)
    (hrow : ∀ q, q < Q → sumN Q (fun q' => P q q') = 1) :
    sumN Q (fun q' => sumN Q (fun q => w q * P q q')) = 1 := by
  have hcomm :
      sumN Q (fun q' => sumN Q (fun q => w q * P q q'))
        = sumN Q (fun q => sumN Q (fun q' => w q * P q q')) := by
    exact Eq.symm (sumN_comm Q Q (fun q q' => w q * P q q'))
  rw [hcomm]
  calc
    sumN Q (fun q => sumN Q (fun q' => w q * P q q'))
        = sumN Q (fun q => w q * sumN Q (fun q' => P q q')) := by
          apply sumN_ext
          intro q hq
          rw [sumN_scale_l]
    _ = sumN Q (fun q => w q * 1) := by
          apply sumN_ext
          intro q hq
          rw [hrow q hq]
    _ = sumN Q w := by
          apply sumN_ext
          intro q hq
          ring
    _ = 1 := hw

theorem v0036_ngq_step08_functional_measure_pushforward
    (Vww VwEta VEtaEta u_w u_eta : ℝ)
    (hdet : Vww * VEtaEta - VwEta * VwEta ≠ 0)
    (Q : ℕ) (w : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hw : sumN Q w = 1)
    (hrow : ∀ q, q < Q → sumN Q (fun q' => P q q') = 1) :
    (u_w * (((VEtaEta / (Vww * VEtaEta - VwEta * VwEta)) * u_w)
        + (((-VwEta) / (Vww * VEtaEta - VwEta * VwEta)) * u_eta))
      + u_eta * ((((-VwEta) / (Vww * VEtaEta - VwEta * VwEta)) * u_w)
        + ((Vww / (Vww * VEtaEta - VwEta * VwEta)) * u_eta))
      = (VEtaEta * u_w * u_w - 2 * VwEta * u_w * u_eta + Vww * u_eta * u_eta)
        / (Vww * VEtaEta - VwEta * VwEta))
    ∧
    (sumN Q (fun q' => sumN Q (fun q => w q * P q q')) = 1) := by
  constructor
  · exact step08_hst_quadratic Vww VwEta VEtaEta u_w u_eta hdet
  · exact step08_mass_pushforward Q w P hw hrow

end V0036Cert

end
