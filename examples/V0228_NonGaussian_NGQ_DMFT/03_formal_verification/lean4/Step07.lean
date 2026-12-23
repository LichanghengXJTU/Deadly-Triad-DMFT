import DMFTFoundations

noncomputable section

namespace V0228Cert

open DMFTFoundations

theorem v0228_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N →
      w_vec j = sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hW :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) * Phi s j) := by
          rw [hW]
    _ = sumN N (fun j =>
          inv_sN * ((sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) * Phi s j)) := by
          rw [sumN_scale_l N inv_sN
            (fun j => (sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) * Phi s j)]
    _ = sumN N (fun j => sumN S_cnt (fun u =>
          (inv_sN * Phi u j * c_w u) * (inv_sN * Phi s j))) := by
      apply sumN_ext
      intro j hj
      rw [sumN_scale_r S_cnt (inv_sN * Phi s j)
        (fun u => inv_sN * Phi u j * c_w u)]
      ring
    _ = sumN S_cnt (fun u => sumN N (fun j =>
          (inv_sN * Phi u j * c_w u) * (inv_sN * Phi s j))) := by
      rw [sumN_comm N S_cnt
        (fun j u => (inv_sN * Phi u j * c_w u) * (inv_sN * Phi s j))]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
      apply sumN_ext
      intro u hu
      unfold gram_from_Phi
      calc
        sumN N (fun j => (inv_sN * Phi u j * c_w u) * (inv_sN * Phi s j))
            = sumN N (fun j =>
                ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
              apply sumN_ext
              intro j hj
              ring
        _ = (sumN N (fun j =>
                (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u := by
              rw [sumN_scale_r N (c_w u)
                (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))]
        _ = ((inv_sN * inv_sN) *
                sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
              rw [sumN_scale_l N (inv_sN * inv_sN)
                (fun j => Phi s j * Phi u j)]

end V0228Cert
