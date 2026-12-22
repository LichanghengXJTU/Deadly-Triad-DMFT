import DMFTFoundations

noncomputable section

namespace V0121Cert

open DMFTFoundations

theorem v0121_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hspan : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hspan j hj]
  rw [h1]
  calc
    inv_sN * sumN N (fun j =>
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            inv_sN *
              ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [sumN_scale_l]
    _ = sumN N (fun j =>
          sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * (Phi s j * Phi u j) * c_w u)) := by
          apply sumN_ext
          intro j hj
          calc
            inv_sN *
                ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
                = (inv_sN * inv_sN * Phi s j) *
                    sumN S_cnt (fun u => Phi u j * c_w u) := by
                  ring
            _ = sumN S_cnt (fun u =>
                  (inv_sN * inv_sN * Phi s j) *
                    (Phi u j * c_w u)) := by
                  rw [sumN_scale_l]
            _ = sumN S_cnt (fun u =>
                  (inv_sN * inv_sN) * (Phi s j * Phi u j) * c_w u) := by
                  apply sumN_ext
                  intro u hu
                  ring
    _ = sumN S_cnt (fun u =>
          sumN N (fun j =>
            (inv_sN * inv_sN) * (Phi s j * Phi u j) * c_w u)) := by
          exact sumN_comm N S_cnt
            (fun j u =>
              (inv_sN * inv_sN) * (Phi s j * Phi u j) * c_w u)
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          calc
            sumN N (fun j =>
                (inv_sN * inv_sN) * (Phi s j * Phi u j) * c_w u)
                = (sumN N (fun j =>
                    (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u := by
                  rw [sumN_scale_r]
            _ = ((inv_sN * inv_sN) *
                    sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                  rw [sumN_scale_l]
            _ = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
                  rfl

end V0121Cert
