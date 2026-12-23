import DMFTFoundations

noncomputable section

namespace V0197Cert

open DMFTFoundations

theorem v0197_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have h2 : sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    calc
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              rw [sumN_scale_l N inv_sN
                (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)]
  have h3 : sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
      = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    calc
      sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              rw [sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
              rw [sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)]
  have h4 : ∀ u,
      (inv_sN * inv_sN) * sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
    intro u
    have hinner : sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
      calc
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
            = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
                apply sumN_ext
                intro j hj
                ring
        _ = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    rw [hinner]
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [h1]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
            rw [h2]
    _ = (inv_sN * inv_sN) * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
            ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [h3]
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) * sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            apply sumN_ext
            intro u hu
            exact h4 u

end V0197Cert
