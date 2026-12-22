import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (h_w : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt
        (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N
          (fun j => inv_sN *
            (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
    ring
  have h2 :
      sumN N
          (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
        sumN N
          (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j _hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have h3 :
      ∀ u, sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
        sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
    intro u
    apply sumN_ext
    intro j _hj
    ring
  have h3s :
      sumN S_cnt
          (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt
          (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro u _hu
    exact h3 u
  have h4 :
      sumN S_cnt
          (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) =
        sumN S_cnt
          (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u _hu
    exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
  have h5 :
      inv_sN *
          (inv_sN *
            sumN S_cnt
              (fun u =>
                (sumN N (fun j => Phi s j * Phi u j)) * c_w u)) =
        sumN S_cnt
          (fun u =>
            ((inv_sN * inv_sN) *
              sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    rw [← mul_assoc]
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u =>
        (sumN N (fun j => Phi s j * Phi u j)) * c_w u)]
    apply sumN_ext
    intro u _hu
    ring
  rw [h1]
  rw [sumN_scale_l N inv_sN
    (fun j =>
      sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)]
  rw [h2]
  rw [sumN_comm N S_cnt
    (fun j u => (Phi u j * c_w u) * Phi s j)]
  rw [h3s]
  rw [h4]
  rw [h5]
  rfl

end V0025Cert
