import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w : Vec) (w_vec : Vec)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  let A : ℕ → ℝ := fun j => sumN S_cnt (fun u => c_w u * Phi u j)
  have h_sum1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => (inv_sN * A j) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  have h_sum2 :
      sumN N (fun j => (inv_sN * A j) * Phi s j)
        = sumN N (fun j => inv_sN * (A j * Phi s j)) := by
    apply sumN_ext
    intro j hj
    ring
  have h_sum3 :
      sumN N (fun j => inv_sN * (A j * Phi s j))
        = inv_sN * sumN N (fun j => A j * Phi s j) := by
    exact sumN_scale_l N inv_sN (fun j => A j * Phi s j)
  have h_left :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) * sumN N (fun j => A j * Phi s j) := by
    rw [h_sum1, h_sum2, h_sum3]
    ring
  have h_double :
      sumN N (fun j => A j * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    dsimp [A]
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have h_commute :
      sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (c_w u * Phi u j) * Phi s j)
  have h_inner : ∀ u : ℕ,
      sumN N (fun j => (c_w u * Phi u j) * Phi s j)
        = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    have h_step :
        sumN N (fun j => (c_w u * Phi u j) * Phi s j)
          = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
      apply sumN_ext
      intro j hj
      ring
    rw [h_step]
    exact sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)
  have h_u :
      sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j))
        = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u hu
    exact h_inner u
  have h_A :
      sumN N (fun j => A j * Phi s j)
        = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    rw [h_double, h_commute, h_u]
  have h_rhs :
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) *
              (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) * sumN N (fun j => A j * Phi s j) := h_left
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
          rw [h_A]
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
          exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))).symm
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          exact h_rhs.symm

end V0035Cert
