import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (h_recon : ∀ j : ℕ, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u : ℕ => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j : ℕ => w_vec j * Phi s j) =
      sumN S_cnt (fun u : ℕ =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_inner : ∀ j : ℕ, j < N →
      w_vec j * Phi s j =
        sumN S_cnt (fun u : ℕ =>
          (inv_sN * Phi s j * Phi u j) * c_w u) := by
    intro j hj
    rw [h_recon j hj]
    calc
      (inv_sN * sumN S_cnt (fun u : ℕ => Phi u j * c_w u)) * Phi s j
          = (sumN S_cnt (fun u : ℕ => Phi u j * c_w u)) *
              (inv_sN * Phi s j) := by ring
      _ = sumN S_cnt (fun u : ℕ =>
              (Phi u j * c_w u) * (inv_sN * Phi s j)) := by
            exact (sumN_scale_r S_cnt (inv_sN * Phi s j)
              (fun u : ℕ => Phi u j * c_w u)).symm
      _ = sumN S_cnt (fun u : ℕ =>
              (inv_sN * Phi s j * Phi u j) * c_w u) := by
            apply sumN_ext
            intro u hu
            ring
  have h_sum :
      sumN N (fun j : ℕ => w_vec j * Phi s j) =
        sumN N (fun j : ℕ =>
          sumN S_cnt (fun u : ℕ =>
            (inv_sN * Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro j hj
    exact h_inner j hj
  have h_inner_u : ∀ u : ℕ,
      inv_sN * sumN N (fun j : ℕ =>
        (inv_sN * Phi s j * Phi u j) * c_w u) =
      gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
    intro u
    rw [← sumN_scale_l N inv_sN (fun j : ℕ =>
      (inv_sN * Phi s j * Phi u j) * c_w u)]
    unfold gram_from_Phi
    calc
      sumN N (fun j : ℕ =>
          inv_sN * ((inv_sN * Phi s j * Phi u j) * c_w u))
          = sumN N (fun j : ℕ =>
              (Phi s j * Phi u j) * ((inv_sN * inv_sN) * c_w u)) := by
            apply sumN_ext
            intro j hj
            ring
      _ = sumN N (fun j : ℕ => Phi s j * Phi u j) *
              ((inv_sN * inv_sN) * c_w u) := by
            rw [sumN_scale_r N ((inv_sN * inv_sN) * c_w u)
              (fun j : ℕ => Phi s j * Phi u j)]
      _ = ((inv_sN * inv_sN) *
              sumN N (fun j : ℕ => Phi s j * Phi u j)) * c_w u := by ring
  calc
    inv_sN * sumN N (fun j : ℕ => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j : ℕ =>
            sumN S_cnt (fun u : ℕ =>
              (inv_sN * Phi s j * Phi u j) * c_w u)) := by
          rw [h_sum]
    _ = inv_sN * sumN S_cnt (fun u : ℕ =>
            sumN N (fun j : ℕ =>
              (inv_sN * Phi s j * Phi u j) * c_w u)) := by
          rw [sumN_comm N S_cnt (fun j u =>
            (inv_sN * Phi s j * Phi u j) * c_w u)]
    _ = sumN S_cnt (fun u : ℕ =>
            inv_sN * sumN N (fun j : ℕ =>
              (inv_sN * Phi s j * Phi u j) * c_w u)) := by
          exact (sumN_scale_l S_cnt inv_sN (fun u : ℕ =>
            sumN N (fun j : ℕ =>
              (inv_sN * Phi s j * Phi u j) * c_w u))).symm
    _ = sumN S_cnt (fun u : ℕ =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          exact h_inner_u u

end V0040Cert

end
