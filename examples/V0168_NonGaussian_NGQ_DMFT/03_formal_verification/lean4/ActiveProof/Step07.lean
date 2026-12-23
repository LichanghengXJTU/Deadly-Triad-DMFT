import DMFTFoundations

noncomputable section

namespace V0168Cert

open DMFTFoundations

theorem v0168_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w : ℕ → ℝ)
    (w_vec : Vec) (s : ℕ)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsub :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N
            (fun j =>
              inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN *
            sumN N
              (fun j =>
                inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
          rw [hsub]
    _ = sumN N
          (fun j =>
            inv_sN *
              (inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := by
          rw [← sumN_scale_l N inv_sN
            (fun j =>
              inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)]
    _ = sumN N
          (fun j =>
            sumN S_cnt
              (fun u =>
                (inv_sN * inv_sN) * (c_w u * Phi u j * Phi s j))) := by
          apply sumN_ext
          intro j hj
          have hS :
              (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j
                = sumN S_cnt
                    (fun u => c_w u * Phi u j * Phi s j) := by
            rw [← sumN_scale_r]
          calc
            inv_sN *
                (inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
                = (inv_sN * inv_sN) *
                    ((sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
                  ring
            _ = (inv_sN * inv_sN) *
                  sumN S_cnt (fun u => c_w u * Phi u j * Phi s j) := by
                  rw [hS]
            _ = sumN S_cnt
                  (fun u =>
                    (inv_sN * inv_sN) * (c_w u * Phi u j * Phi s j)) := by
                  rw [← sumN_scale_l]
    _ = sumN S_cnt
          (fun u =>
            sumN N
              (fun j =>
                (inv_sN * inv_sN) * (c_w u * Phi u j * Phi s j))) := by
          exact sumN_comm N S_cnt
            (fun j u => (inv_sN * inv_sN) * (c_w u * Phi u j * Phi s j))
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          have hfac :
              sumN N (fun j => c_w u * Phi u j * Phi s j)
                = c_w u * sumN N (fun j => Phi u j * Phi s j) := by
            calc
              sumN N (fun j => c_w u * Phi u j * Phi s j)
                  = sumN N (fun j => c_w u * (Phi u j * Phi s j)) := by
                    apply sumN_ext
                    intro j hj
                    ring
              _ = c_w u * sumN N (fun j => Phi u j * Phi s j) := by
                    rw [sumN_scale_l]
          have hswap :
              sumN N (fun j => Phi u j * Phi s j)
                = sumN N (fun j => Phi s j * Phi u j) := by
            apply sumN_ext
            intro j hj
            ring
          calc
            sumN N
                (fun j =>
                  (inv_sN * inv_sN) * (c_w u * Phi u j * Phi s j))
                = (inv_sN * inv_sN) *
                    sumN N (fun j => c_w u * Phi u j * Phi s j) := by
                  rw [sumN_scale_l]
            _ = (inv_sN * inv_sN) *
                    (c_w u * sumN N (fun j => Phi u j * Phi s j)) := by
                  rw [hfac]
            _ = (inv_sN * inv_sN) *
                    (c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
                  rw [hswap]
            _ = ((inv_sN * inv_sN) *
                    sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                  ring

end V0168Cert
