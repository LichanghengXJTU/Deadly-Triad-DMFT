import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step08_functional_measure_pushforward
    (Q : ℕ)
    (hQ : 0 < Q)
    (kww koff kpp x y : ℝ)
    (w : ℕ → ℝ)
    (P : ℕ → ℕ → ℝ)
    (hrow : ∀ r, r < Q → sumN Q (fun q => P r q) = 1) :
    ( ( (x * (kpp * x - koff * y) + y * (kww * y - koff * x)) / (2 * (kww * kpp - koff ^ 2)),
        sumN Q (fun q => sumN Q (fun r => w r * P r q)) )
      =
      ( (kpp * x ^ 2 - 2 * koff * x * y + kww * y ^ 2) / (2 * (kww * kpp - koff ^ 2)),
        sumN Q w ) ) := by
  apply Prod.ext
  · have hnum : x * (kpp * x - koff * y) + y * (kww * y - koff * x)
        = kpp * x ^ 2 - 2 * koff * x * y + kww * y ^ 2 := by
      ring
    exact congrArg (fun t : ℝ => t / (2 * (kww * kpp - koff ^ 2))) hnum
  · calc
      sumN Q (fun q => sumN Q (fun r => w r * P r q))
        = sumN Q (fun r => sumN Q (fun q => w r * P r q)) := by
          exact sumN_comm Q Q (fun i j => w j * P j i)
      _ = sumN Q (fun r => w r * sumN Q (fun q => P r q)) := by
          apply sumN_ext
          intro r hr
          rw [sumN_scale_l Q (w r) (fun q => P r q)]
      _ = sumN Q (fun r => w r * 1) := by
          apply sumN_ext
          intro r hr
          rw [hrow r hr]
      _ = sumN Q w := by
          apply sumN_ext
          intro r hr
          simp

end V0032Cert
