import DMFTFoundations

noncomputable section

namespace V0234Cert

open DMFTFoundations

theorem v0234_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ)
    (Phi : Mat)
    (w_vec c_w : Vec)
    (s : ℕ)
    (sN inv_sN : ℝ)
    (hinv : inv_sN * sN = 1)
    (hc_w : ∀ j, j < N →
      sumN S_cnt (fun u => Phi u j * c_w u) = sN * w_vec j) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) *
                ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
              apply sumN_ext
              intro u hu
              unfold gram_from_Phi
              ring
      _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              exact sumN_scale_l S_cnt (inv_sN * inv_sN)
                (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
  have h2 :
      sumN S_cnt (fun u =>
        (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    calc
      sumN S_cnt (fun u =>
        (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
          = sumN S_cnt (fun u =>
              sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
              apply sumN_ext
              intro u hu
              exact (sumN_scale_r N (c_w u)
                (fun j => Phi s j * Phi u j)).symm
      _ = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
              exact sumN_comm S_cnt N
                (fun u j => (Phi s j * Phi u j) * c_w u)
  have h3 : ∀ j, j < N →
      sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)
        = Phi s j * (sN * w_vec j) := by
    intro j hj
    calc
      sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)
          = sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u)) := by
              apply sumN_ext
              intro u hu
              ring
      _ = Phi s j * sumN S_cnt (fun u => Phi u j * c_w u) := by
              exact sumN_scale_l S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)
      _ = Phi s j * (sN * w_vec j) := by rw [hc_w j hj]
  have h4 :
      sumN N (fun j => Phi s j * (sN * w_vec j))
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro j hj
    exact (h3 j hj).symm
  have h5 :
      (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (sN * w_vec j))
        = inv_sN * sumN N (fun j => w_vec j * Phi s j) := by
    calc
      (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (sN * w_vec j))
          = sumN N (fun j =>
              (inv_sN * inv_sN) * (Phi s j * (sN * w_vec j))) := by
              exact (sumN_scale_l N (inv_sN * inv_sN)
                (fun j => Phi s j * (sN * w_vec j))).symm
      _ = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := by
              apply sumN_ext
              intro j hj
              have hscalar :
                  (inv_sN * inv_sN) * (sN * w_vec j) = inv_sN * w_vec j := by
                calc
                  (inv_sN * inv_sN) * (sN * w_vec j)
                      = ((inv_sN * inv_sN) * sN) * w_vec j := by ring
                  _ = (inv_sN * (inv_sN * sN)) * w_vec j := by
                        rw [mul_assoc inv_sN inv_sN sN]
                  _ = (inv_sN * 1) * w_vec j := by rw [hinv]
                  _ = inv_sN * w_vec j := by ring
              calc
                (inv_sN * inv_sN) * (Phi s j * (sN * w_vec j))
                    = Phi s j * ((inv_sN * inv_sN) * (sN * w_vec j)) := by ring
                _ = Phi s j * (inv_sN * w_vec j) := by rw [hscalar]
                _ = inv_sN * (w_vec j * Phi s j) := by ring
      _ = inv_sN * sumN N (fun j => w_vec j * Phi s j) := by
              exact sumN_scale_l N inv_sN (fun j => w_vec j * Phi s j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (sN * w_vec j)) := h5.symm
    _ = (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
          rw [h4]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
          rw [← h2]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h1.symm

end V0234Cert

end
