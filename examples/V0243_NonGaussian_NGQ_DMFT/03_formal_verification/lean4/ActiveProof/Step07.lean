import DMFTFoundations

noncomputable section

namespace V0243Cert

open DMFTFoundations

theorem v0243_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat)
    (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw_ext :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have hscale :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    rw [sumN_ext N
      (fun j =>
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      (fun j =>
        inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j))
      (by intro j hj; ring)]
    exact sumN_scale_l N inv_sN
      (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
  have hexpand :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have hcomm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (Phi u j * c_w u) * Phi s j)
  have hterm :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext
    intro u hu
    rw [sumN_ext N
      (fun j => (Phi u j * c_w u) * Phi s j)
      (fun j => (Phi s j * Phi u j) * c_w u)
      (by intro j hj; ring)]
    exact sumN_scale_r N (c_w u)
      (fun j => Phi s j * Phi u j)
  have hfinal :
      (inv_sN * inv_sN) * sumN S_cnt (fun u =>
          sumN N (fun j => Phi s j * Phi u j) * c_w u)
        = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [hw_ext]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [hscale]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          ring
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          rw [hexpand]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [hcomm]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          rw [hterm]
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [hfinal]

end V0243Cert
