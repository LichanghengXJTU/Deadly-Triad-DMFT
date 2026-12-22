import DMFTFoundations

noncomputable section

namespace V0091Cert

open DMFTFoundations

theorem v0091_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hspan : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_sum_w :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [hspan j hj]
    ring
  have h_lhs :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j =>
              sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j) := by
    rw [h_sum_w]
    rw [sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)]
    ring
  have h_inner_scale :
      ∀ j : ℕ,
        sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j
          = sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j) := by
    intro j
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => c_w u * Phi u j)).symm
  have h_comm :
      sumN N (fun j =>
          sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)
        = sumN S_cnt (fun u =>
            sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
    calc
      sumN N (fun j =>
          sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)
          = sumN N (fun j =>
              sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
            apply sumN_ext
            intro j tj
            exact h_inner_scale j
      _ = sumN S_cnt (fun u =>
            sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
            exact sumN_comm N S_cnt
              (fun j u => (c_w u * Phi u j) * Phi s j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
          rw [h_lhs, h_comm]
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
          exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j))).symm
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          have h_gram :
              gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u
                = ((inv_sN * inv_sN) *
                    sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
            rfl
          rw [h_gram]
          have h_factor :
              sumN N (fun j => (c_w u * Phi u j) * Phi s j)
                = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
            calc
              sumN N (fun j => (c_w u * Phi u j) * Phi s j)
                  = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
                    apply sumN_ext
                    intro j tj
                    ring
              _ = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
                    exact sumN_scale_l N (c_w u)
                      (fun j => Phi s j * Phi u j)
          rw [h_factor]
          ring

end V0091Cert
