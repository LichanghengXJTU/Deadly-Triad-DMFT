import DMFTFoundations

noncomputable section

namespace V0192Cert

open DMFTFoundations

theorem v0192_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hspan : ∀ j : ℕ, j < N →
      w_vec j = sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    calc
      w_vec j * Phi s j
          = (sumN S_cnt (fun u => inv_sN * Phi u j * c_w u)) * Phi s j := by
              rw [hspan j hj]
      _ = sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j) := by
              exact (sumN_scale_r S_cnt (Phi s j)
                (fun u => inv_sN * Phi u j * c_w u)).symm
  have hcomm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt (fun u =>
          sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (inv_sN * Phi u j * c_w u) * Phi s j)
  have hfac : ∀ u : ℕ,
      sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j) =
        (inv_sN * c_w u) * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    calc
      sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (inv_sN * c_w u) * (Phi s j * Phi u j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = (inv_sN * c_w u) * sumN N (fun j => Phi s j * Phi u j) := by
              exact sumN_scale_l N (inv_sN * c_w u)
                (fun j => Phi s j * Phi u j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
              rw [hsum]
    _ = inv_sN * sumN S_cnt (fun u =>
            sumN N (fun j => (inv_sN * Phi u j * c_w u) * Phi s j)) := by
              rw [hcomm]
    _ = sumN S_cnt (fun u =>
            inv_sN * sumN N (fun j =>
              (inv_sN * Phi u j * c_w u) * Phi s j)) := by
              exact (sumN_scale_l S_cnt inv_sN
                (fun u => sumN N (fun j =>
                  (inv_sN * Phi u j * c_w u) * Phi s j))).symm
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
              apply sumN_ext
              intro u hu
              rw [hfac u]
              unfold gram_from_Phi
              ring

end V0192Cert

end
