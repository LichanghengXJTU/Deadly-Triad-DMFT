import DMFTFoundations

noncomputable section
namespace V0020Cert
open DMFTFoundations

theorem v0020_ngq_step05_trace_Q_parameters
    (N M B : ℕ) (w theta_pi : Vec) (phi psi : ℕ → Vec)
    (F h u : ℕ → ℝ) (kc ka : ℝ)
    (_hh : ∀ b, h b = dot N w (phi b) / Real.sqrt (N : ℝ))
    (_hu : ∀ b, u b = dot M theta_pi (psi b) / Real.sqrt (M : ℝ)) :
    (((B : ℝ)⁻¹ * sumN B (fun b => (kc * h b) * (kc * h b)))
        = kc ^ 2 * ((B : ℝ)⁻¹ * sumN B (fun b => h b * h b))) ∧
    (((B : ℝ)⁻¹ * sumN B (fun b => (ka * F b * u b) * (ka * F b * u b)))
        = ka ^ 2 * ((B : ℝ)⁻¹ * sumN B (fun b => F b * F b * u b * u b))) ∧
    (((B : ℝ)⁻¹ * sumN B (fun b => (kc * h b) * (ka * F b * u b)))
        = kc * ka * ((B : ℝ)⁻¹ * sumN B (fun b => F b * h b * u b))) := by
  constructor
  · rw [show (fun b => (kc * h b) * (kc * h b))
          = (fun b => kc ^ 2 * (h b * h b)) by
        funext b
        ring]
    rw [sumN_scale_l]
    ring
  · constructor
    · rw [show (fun b => (ka * F b * u b) * (ka * F b * u b))
            = (fun b => ka ^ 2 * (F b * F b * u b * u b)) by
          funext b
          ring]
      rw [sumN_scale_l]
      ring
    · rw [show (fun b => (kc * h b) * (ka * F b * u b))
            = (fun b => (kc * ka) * (F b * h b * u b)) by
          funext b
          ring]
      rw [sumN_scale_l]
      ring

end V0020Cert

end
