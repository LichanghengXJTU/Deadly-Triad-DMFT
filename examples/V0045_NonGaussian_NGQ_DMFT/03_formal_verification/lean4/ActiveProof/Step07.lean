import DMFTFoundations

noncomputable section

namespace V0045Cert

open DMFTFoundations

theorem v0045_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (s : ℕ)
    (Phi : Mat) (c_w w_vec : Vec)
    (h_w : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j]
  have h2 :
      inv_sN * sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = (inv_sN * inv_sN) *
          sumN N (fun j =>
            (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    have h2a :
        sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = inv_sN *
            sumN N (fun j =>
              (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
      calc
        sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
            = sumN N (fun j =>
                inv_sN *
                  ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
                apply sumN_ext
                intro j hj
                ring
        _ = inv_sN *
              sumN N (fun j =>
                (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
                rw [sumN_scale_l]
    rw [h2a]
    ring
  have h3 :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              rw [← sumN_scale_r S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u =>
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
              rw [sumN_comm N S_cnt
                (fun j u => (Phi u j * c_w u) * Phi s j)]
      _ = sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              apply sumN_ext
              intro u hu
              calc
                sumN N (fun j => (Phi u j * c_w u) * Phi s j)
                    = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
                        apply sumN_ext
                        intro j hj
                        ring
                _ = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                        rw [sumN_scale_r]
  have hdef : ∀ u : ℕ,
      gram_from_Phi N (inv_sN * inv_sN) Phi s u =
        (inv_sN * inv_sN) *
          sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    rfl
  have hR :
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) =
        (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              ((inv_sN * inv_sN) *
                sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              apply sumN_ext
              intro u hu
              rw [hdef u]
      _ = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) *
                ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
              apply sumN_ext
              intro u hu
              ring
      _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              rw [sumN_scale_l]
  rw [h1]
  rw [h2]
  rw [h3]
  exact hR.symm

end V0045Cert
