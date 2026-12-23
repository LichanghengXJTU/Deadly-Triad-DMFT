import DMFTFoundations

noncomputable section

namespace V0257Cert

open DMFTFoundations

theorem v0257_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (Phi : Mat) (inv_sN : ℝ)
    (w_vec c_w : Vec)
    (h_w : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u))
    : inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  have h2 :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    ring
  have h3 :
      sumN N (fun j =>
          inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j))
        = inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) :=
    sumN_scale_l N inv_sN
      (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
  have h4 :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have h5 :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) :=
    sumN_comm N S_cnt
      (fun j u => (Phi u j * c_w u) * Phi s j)
  have h6 :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) *
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)) :=
    (sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))).symm
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [h1]
    _ = inv_sN * sumN N (fun j =>
          inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [h2]
    _ = inv_sN *
          (inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [h3]
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          ring
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          rw [h4]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [h5]
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := h6
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          have hs :
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)
                = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
            apply sumN_ext
            intro j hj
            ring
          have hsc :
              sumN N (fun j => (Phi s j * Phi u j) * c_w u)
                = (sumN N (fun j => Phi s j * Phi u j)) * c_w u :=
            sumN_scale_r N (c_w u)
              (fun j => Phi s j * Phi u j)
          rw [hs, hsc]
          ring

end V0257Cert
