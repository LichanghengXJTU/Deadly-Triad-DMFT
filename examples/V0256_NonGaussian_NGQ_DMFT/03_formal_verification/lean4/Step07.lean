import DMFTFoundations

noncomputable section

namespace V0256Cert

open DMFTFoundations

theorem v0256_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j]
  have h2 : sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    have hpoint : ∀ j, (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
      intro j
      calc
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
            = inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by ring
        _ = inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
              rw [← sumN_scale_r]
        _ = inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
              congr 1
              apply sumN_ext
              intro u hu
              ring
    calc
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
              apply sumN_ext
              intro j hj
              exact hpoint j
      _ = inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
              rw [sumN_scale_l]
  have h3 : inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = (inv_sN * inv_sN) * sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    rw [h1, h2]
    ring
  have h4 : sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
      = sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi s j * Phi u j) * c_w u)
  have h5 : (inv_sN * inv_sN) * sumN S_cnt
        (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u))
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    calc
      (inv_sN * inv_sN) * sumN N (fun j => (Phi s j * Phi u j) * c_w u)
          = (inv_sN * inv_sN) * (sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
              rw [sumN_scale_r]
      _ = ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
              ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) * sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := h3
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by rw [h4]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h5

end V0256Cert
