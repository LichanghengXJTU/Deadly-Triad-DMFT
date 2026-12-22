import DMFTFoundations

noncomputable section

namespace V0055Cert
open DMFTFoundations

theorem v0055_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_replace :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  have h_factor_inv :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    calc
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j =>
              inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              rw [sumN_scale_l]
  have h_to_inner :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
  have h_swap :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have h_gram :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro j hj
              ring
      _ = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
              rw [sumN_scale_r]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              rw [h_replace]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
              rw [h_factor_inv]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              ring
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              rw [h_to_inner]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
              rw [h_swap]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              rw [h_gram]
    _ = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) *
              ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
              rw [sumN_scale_l]
    _ = sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) *
              sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              apply sumN_ext
              intro u hu
              ring
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
              apply sumN_ext
              intro u hu
              unfold gram_from_Phi
              rfl

end V0055Cert
