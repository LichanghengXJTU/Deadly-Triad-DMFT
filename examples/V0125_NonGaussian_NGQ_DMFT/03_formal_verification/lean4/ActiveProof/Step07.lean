import DMFTFoundations

noncomputable section

namespace V0125Cert

open DMFTFoundations

theorem v0125_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hc : ∀ j, j < N →
      inv_sN * sumN S_cnt (fun u => Phi u j * c_w u) = w_vec j) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_rhs1 :
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = sumN S_cnt (fun u => sumN N (fun j =>
            (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))) := by
    apply sumN_ext
    intro u _
    dsimp [gram_from_Phi]
    rw [mul_assoc (inv_sN * inv_sN)
          (sumN N (fun j => Phi s j * Phi u j)) (c_w u)]
    rw [← sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    rw [← sumN_scale_l N (inv_sN * inv_sN)
          (fun j => (Phi s j * Phi u j) * c_w u)]
  have h_rhs2 :
      sumN S_cnt (fun u => sumN N (fun j =>
          (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u)))
        = sumN N (fun j => sumN S_cnt (fun u =>
          (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))) := by
    exact sumN_comm S_cnt N (fun u j =>
      (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))
  have h_rhs3 :
      sumN N (fun j => sumN S_cnt (fun u =>
          (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u)))
        = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := by
    apply sumN_ext
    intro j hj
    have hfac :
        sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))
          = (inv_sN * inv_sN * Phi s j) *
              sumN S_cnt (fun u => Phi u j * c_w u) := by
      rw [← sumN_scale_l S_cnt (inv_sN * inv_sN * Phi s j)
            (fun u => Phi u j * c_w u)]
      apply sumN_ext
      intro u _
      ring
    rw [hfac]
    calc
      (inv_sN * inv_sN * Phi s j) *
          sumN S_cnt (fun u => Phi u j * c_w u)
          = (inv_sN * Phi s j) *
              (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) := by
              ring
      _ = (inv_sN * Phi s j) * w_vec j := by
              rw [hc j hj]
      _ = inv_sN * (w_vec j * Phi s j) := by
              ring
  have h_lhs :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := by
    rw [sumN_scale_l N inv_sN (fun j => w_vec j * Phi s j)]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := h_lhs
    _ = sumN N (fun j => sumN S_cnt (fun u =>
          (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))) := h_rhs3.symm
    _ = sumN S_cnt (fun u => sumN N (fun j =>
          (inv_sN * inv_sN) * ((Phi s j * Phi u j) * c_w u))) := h_rhs2.symm
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := h_rhs1.symm

end V0125Cert

end
