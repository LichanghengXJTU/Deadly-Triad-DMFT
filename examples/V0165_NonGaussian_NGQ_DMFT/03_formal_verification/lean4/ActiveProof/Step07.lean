import DMFTFoundations

noncomputable section

namespace V0165Cert

open DMFTFoundations

theorem v0165_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (s : ℕ) (c_w : ℕ → ℝ) (w_vec : Vec)
    (h_w : ∀ j, j < N → w_vec j =
      inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_wp :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          inv_sN * sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j))) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
    rw [mul_assoc]
    have h_term :
        sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j) =
          sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j)) := by
      apply sumN_ext
      intro u hu
      ring
    rw [← sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)]
    rw [h_term]
  have h_pull :
      sumN S_cnt (fun u => sumN N (fun j => c_w u * (Phi s j * Phi u j))) =
        sumN S_cnt (fun u =>
          c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u hu
    rw [sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)]
  have h_final :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            c_w u * sumN N (fun j => Phi s j * Phi u j)) =
        sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j))) := by
          rw [h_wp]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j)))) := by
          rw [sumN_scale_l N inv_sN
            (fun j => sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j)))]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => c_w u * (Phi s j * Phi u j))) := by
          ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => c_w u * (Phi s j * Phi u j))) := by
          rw [sumN_comm N S_cnt
            (fun j u => c_w u * (Phi s j * Phi u j))]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
          rw [h_pull]
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          exact h_final

end V0165Cert
