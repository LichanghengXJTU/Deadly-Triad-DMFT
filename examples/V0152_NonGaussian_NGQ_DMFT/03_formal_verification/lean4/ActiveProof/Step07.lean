import DMFTFoundations

noncomputable section

namespace V0152Cert

open DMFTFoundations

theorem v0152_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (w_vec c_w : Vec)
    (hw : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw_sum :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  rw [hw_sum]
  have h_move :
      inv_sN * sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))) := by
    rw [← sumN_scale_l N inv_sN (fun j =>
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    apply sumN_ext
    intro j hj
    calc
      inv_sN * ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = (inv_sN * inv_sN) *
              (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by ring
      _ = (inv_sN * inv_sN) *
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
            rw [sumN_scale_r]
      _ = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j)) := by
            rw [sumN_scale_l]
  rw [h_move]
  rw [sumN_comm N S_cnt (fun j u =>
    (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))]
  apply sumN_ext
  intro u hu
  calc
    sumN N (fun j =>
        (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))
        = sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
          apply sumN_ext
          intro j hj
          ring
    _ = (sumN N (fun j =>
            (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u := by
          rw [sumN_scale_r]
    _ = ((inv_sN * inv_sN) *
            sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
          rw [sumN_scale_l]
    _ = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := rfl

end V0152Cert
