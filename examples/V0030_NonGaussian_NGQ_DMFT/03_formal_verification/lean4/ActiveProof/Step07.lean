import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => Phi u j * Phi s j * c_w u)) := by
    congr 1
    apply sumN_ext
    intro j _hj
    rw [hw j]
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              ring
      _ = inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
              congr 1
              rw [← sumN_scale_r S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)]
      _ = inv_sN * sumN S_cnt (fun u => Phi u j * Phi s j * c_w u) := by
              congr 1
              apply sumN_ext
              intro u _hu
              ring
  have h2 :
      inv_sN * sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => Phi u j * Phi s j * c_w u))
        = (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * Phi s j * c_w u)) := by
    rw [sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => Phi u j * Phi s j * c_w u))]
    ring
  have h3 :
      (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * Phi s j * c_w u))
        = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi u j * Phi s j * c_w u)) := by
    rw [sumN_comm N S_cnt
      (fun j u => Phi u j * Phi s j * c_w u)]
  have h4 :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi u j * Phi s j * c_w u))
        = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => sumN N (fun j => Phi u j * Phi s j * c_w u))]
    apply sumN_ext
    intro u _hu
    have hu1 :
        sumN N (fun j => Phi u j * Phi s j * c_w u)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j _hj
      ring
    have hu2 :
        sumN N (fun j => (Phi s j * Phi u j) * c_w u)
          = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
      exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
    calc
      (inv_sN * inv_sN) * sumN N (fun j => Phi u j * Phi s j * c_w u)
          = (inv_sN * inv_sN) *
              (sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
              rw [hu1, hu2]
      _ = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
              unfold gram_from_Phi
              ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => Phi u j * Phi s j * c_w u)) := h1
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * Phi s j * c_w u)) := h2
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi u j * Phi s j * c_w u)) := h3
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h4

end V0030Cert
