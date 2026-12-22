import DMFTFoundations

noncomputable section

namespace V0102Cert

open DMFTFoundations

theorem v0102_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt
        (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum_rewrite :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
    ring
  rw [hsum_rewrite]
  rw [sumN_scale_l N inv_sN
    (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)]
  have hfactor :
      inv_sN * (inv_sN *
          sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) =
        (inv_sN * inv_sN) *
          sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    ring
  rw [hfactor]
  have hinner :
      sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  rw [hinner]
  rw [sumN_comm N S_cnt
    (fun j u => (Phi u j * c_w u) * Phi s j)]
  rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
    (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
  apply sumN_ext
  intro u hu
  unfold gram_from_Phi
  have hc :
      sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
        (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
    rw [← sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    apply sumN_ext
    intro j hj
    ring
  rw [hc]
  ring

end V0102Cert
