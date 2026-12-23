import DMFTFoundations

noncomputable section

namespace V0177Cert

open DMFTFoundations

theorem v0177_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
    rw [← sumN_scale_r S_cnt (Phi s j) (fun u => inv_sN * Phi u j * c_w u)]
  have h2 :
      sumN N (fun j => sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (inv_sN * Phi u j * c_w u) * Phi s j)
  have h3 :
      inv_sN * sumN S_cnt (fun u => sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => inv_sN * sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
    exact (sumN_scale_l S_cnt inv_sN
      (fun u => sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j))).symm
  have h4 :
      sumN S_cnt (fun u => inv_sN * sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    have hinner :
        sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (inv_sN * c_w u) * (Phi s j * Phi u j)) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hinner]
    rw [sumN_scale_l N (inv_sN * c_w u) (fun j => Phi s j * Phi u j)]
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
          rw [h1]
    _ = inv_sN * sumN S_cnt (fun u => sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
          rw [h2]
    _ = sumN S_cnt (fun u => inv_sN * sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := h3
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h4

end V0177Cert

end
