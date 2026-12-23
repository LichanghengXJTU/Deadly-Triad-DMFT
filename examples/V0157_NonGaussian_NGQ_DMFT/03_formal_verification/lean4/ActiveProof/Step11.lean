import DMFTFoundations

noncomputable section

namespace V0157Cert

open DMFTFoundations

theorem v0157_ngq_step11_cramer_quenched_and_gram_isometry
    (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q) :
    let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm := sumN Q omega_raw
    let w_R_q := fun q => omega_raw q / Z_norm
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2
    let K_L := gram_from_Phi N inv_N Phi
    let K_R := gram_from_Phi N inv_N Psi
    (sumN Q w_R_q = 1) ∧
    (frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))) := by
  have h48 := eq48_quenched_quantile_damping_bessel_and_rect_gram
    Q S_cnt N F_vec cw_norm_vec F_star c_star inv_N Phi Psi M1 M2 hQ2
  dsimp only at h48 ⊢
  exact ⟨h48.2.1.2, h48.2.2.2⟩

end V0157Cert
