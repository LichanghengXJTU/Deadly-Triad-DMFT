import DMFTFoundations

noncomputable section

namespace V0096Cert

open DMFTFoundations

theorem v0096_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w : ℕ → ℝ)
    (s : ℕ) (w_vec : ℕ → ℝ)
    (hw : ∀ j, j < N → w_vec j =
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt
        (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have h2 : sumN N (fun j =>
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = inv_sN * sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    have h2a : sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
      apply sumN_ext
      intro j hj
      calc
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
            = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              ring
        _ = inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
              rw [sumN_scale_r S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)]
    rw [h2a, sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [h1]
    _ = inv_sN * inv_sN * sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          rw [h2]
          ring
    _ = inv_sN * inv_sN * sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [sumN_comm N S_cnt
            (fun j u => (Phi u j * c_w u) * Phi s j)]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          have h3 : sumN N (fun j => (Phi u j * c_w u) * Phi s j)
              = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
            have h4 : sumN N (fun j => (Phi u j * c_w u) * Phi s j)
                = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro j hj
              ring
            rw [h4, sumN_scale_r N (c_w u)
              (fun j => Phi s j * Phi u j)]
          rw [h3]
          ring

end V0096Cert
