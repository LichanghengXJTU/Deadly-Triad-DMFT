import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

theorem v0263_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply congrArg (fun x : ℝ => inv_sN * x)
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  have h_inner : ∀ j : ℕ,
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = inv_sN *
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
    intro j
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
        ring
      _ = inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
        rw [sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
  have h2 :
      inv_sN * sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    calc
      inv_sN * sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = inv_sN * sumN N (fun j =>
              inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
        apply congrArg (fun x : ℝ => inv_sN * x)
        apply sumN_ext
        intro j hj
        exact h_inner j
      _ = inv_sN * (inv_sN * sumN N (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))) := by
        rw [sumN_scale_l N inv_sN
          (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))]
      _ = (inv_sN * inv_sN) * sumN N (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
        ring
  have h_comm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have h_u : ∀ u : ℕ,
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
        apply sumN_ext
        intro j hj
        ring
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
        rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
  have h3 :
      (inv_sN * inv_sN) * sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u =>
              sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply congrArg (fun x : ℝ => (inv_sN * inv_sN) * x)
    rw [h_comm]
    apply sumN_ext
    intro u hu
    exact h_u u
  have h4 :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u)
        = sumN S_cnt
            (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  exact h1.trans (h2.trans (h3.trans h4))

end V0263Cert
