import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step06_weighted_macro_split
    (B : ℕ) (q lin jq lam cent traj logdet : ℕ → ℝ)
    (hcent : ∀ b, b < B → cent b = q b - 2 * lin b + jq b) :
    sumN B (fun b => q b / 2 - lin b + jq b / 2 + lam b)
        + sumN B (fun b => -lam b + logdet b / 2)
        + sumN B traj
      = sumN B (fun b => cent b / 2 + logdet b / 2 + traj b) := by
  have h1 :
      sumN B (fun b => q b / 2 - lin b + jq b / 2 + lam b)
        + sumN B (fun b => -lam b + logdet b / 2)
      = sumN B (fun b =>
          (q b / 2 - lin b + jq b / 2 + lam b)
            + (-lam b + logdet b / 2)) :=
    (sumN_plus B
      (fun b => q b / 2 - lin b + jq b / 2 + lam b)
      (fun b => -lam b + logdet b / 2)).symm
  have h2 :
      sumN B (fun b =>
          (q b / 2 - lin b + jq b / 2 + lam b)
            + (-lam b + logdet b / 2))
        + sumN B traj
      = sumN B (fun b =>
          ((q b / 2 - lin b + jq b / 2 + lam b)
            + (-lam b + logdet b / 2)) + traj b) :=
    (sumN_plus B
      (fun b =>
        (q b / 2 - lin b + jq b / 2 + lam b)
          + (-lam b + logdet b / 2))
      traj).symm
  calc
    sumN B (fun b => q b / 2 - lin b + jq b / 2 + lam b)
        + sumN B (fun b => -lam b + logdet b / 2)
        + sumN B traj
        = (sumN B (fun b => q b / 2 - lin b + jq b / 2 + lam b)
            + sumN B (fun b => -lam b + logdet b / 2))
          + sumN B traj := rfl
    _ = sumN B (fun b =>
          (q b / 2 - lin b + jq b / 2 + lam b)
            + (-lam b + logdet b / 2))
          + sumN B traj := by rw [h1]
    _ = sumN B (fun b =>
          ((q b / 2 - lin b + jq b / 2 + lam b)
            + (-lam b + logdet b / 2)) + traj b) := h2
    _ = sumN B (fun b => cent b / 2 + logdet b / 2 + traj b) := by
      apply sumN_ext
      intro b hb
      rw [hcent b hb]
      ring

end V0040Cert
