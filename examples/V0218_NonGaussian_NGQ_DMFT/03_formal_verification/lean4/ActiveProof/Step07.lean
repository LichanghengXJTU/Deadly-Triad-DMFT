import DMFTFoundations

noncomputable section

namespace V0218Cert

open DMFTFoundations

theorem v0218_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (s : ℕ)
    (w_vec c_w : Vec)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_sum1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have h_inner : ∀ j,
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
    intro j
    have h2 :
        sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j
          = sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
      calc
        sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j
            = sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
                rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
        _ = sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
                apply sumN_ext
                intro u hu
                ring
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by ring
      _ = inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by rw [h2]
  have h_step1 :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro j hj
    exact h_inner j
  have h_factor :
      sumN N (fun j =>
          inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    rw [sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))]
  have h_comm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    rw [sumN_comm N S_cnt (fun j u => (Phi s j * Phi u j) * c_w u)]
  have h_inner2 : ∀ u : ℕ,
      sumN N (fun j => (Phi s j * Phi u j) * c_w u)
        = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
    intro u
    rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
  have h_D :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi s j * Phi u j) * c_w u))
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    exact h_inner2 u
  have h_g : ∀ u : ℕ,
      gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u
        = (inv_sN * inv_sN) *
            ((sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    intro u
    unfold gram_from_Phi
    ring
  have h_rhs :
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) *
                ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
                apply sumN_ext
                intro u hu
                exact h_g u
      _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
                rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
                  (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              rw [h_sum1]
    _ = inv_sN * sumN N (fun j =>
          inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
            rw [h_step1]
    _ = inv_sN *
          (inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))) := by
              rw [h_factor]
    _ = inv_sN *
          (inv_sN * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi s j * Phi u j) * c_w u))) := by
              rw [h_comm]
    _ = inv_sN *
          (inv_sN * sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
              rw [h_D]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
              ring
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            rw [h_rhs]

end V0218Cert
