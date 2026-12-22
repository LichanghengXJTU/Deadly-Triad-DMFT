import DMFTFoundations

noncomputable section

namespace V0116Cert

open DMFTFoundations

theorem v0116_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u))
    (s : ℕ) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [hsum]
    _ = sumN N (fun j =>
            inv_sN * ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [← sumN_scale_l N inv_sN
              (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    _ = sumN N (fun j =>
            ((inv_sN * inv_sN) * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          apply sumN_ext
          intro j hj
          ring
    _ = sumN N (fun j =>
            (inv_sN * inv_sN) * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          apply sumN_ext
          intro j hj
          ring
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [sumN_scale_l N (inv_sN * inv_sN)
              (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          apply congrArg (fun z => (inv_sN * inv_sN) * z)
          apply sumN_ext
          intro j hj
          exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
          apply congrArg (fun z => (inv_sN * inv_sN) * z)
          apply sumN_ext
          intro u hu
          have h_inner : sumN N (fun j => (Phi u j * c_w u) * Phi s j)
              = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
            apply sumN_ext
            intro j hj
            ring
          exact h_inner
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            (sumN N (fun j => (Phi s j * Phi u j) * c_w u))) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u))]
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
          apply sumN_ext
          intro u hu
          rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0116Cert

end
