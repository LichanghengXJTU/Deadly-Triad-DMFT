import DMFTFoundations

noncomputable section

namespace V0255Cert

open DMFTFoundations

theorem v0255_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (w_vec c_w : Vec)
    (h_w : ∀ j, w_vec j =
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
    sumN S_cnt (fun u =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j]
  have h2 :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    rw [← sumN_scale_l N inv_sN
      (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    apply sumN_ext
    intro j hj
    ring
  have h3 :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u =>
            (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have h4 :
      sumN N (fun j => sumN S_cnt (fun u =>
            (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j =>
            (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (Phi u j * c_w u) * Phi s j)
  have h5 :
      sumN S_cnt (fun u => sumN N (fun j =>
            (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    have hju :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j hj
      ring
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := hju
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
            exact sumN_scale_r N (c_w u)
              (fun j => Phi s j * Phi u j)
  have h6 :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
          rw [h1, h2, h3, h4, h5]
          ring
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h6

end V0255Cert
