import DMFTFoundations
noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec)
    (hw : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]

  have h2 :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        sumN N (fun j =>
          inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    ring

  have h3 :
      sumN N (fun j =>
          inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) =
        inv_sN * sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    rw [sumN_scale_l]

  have h4 :
      sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm

  have h5 :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (Phi u j * c_w u) * Phi s j)

  have h6 : ∀ u : ℕ,
      sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
        sumN N (fun j => Phi s j * Phi u j) * c_w u := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro j hj
              ring
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
              rw [sumN_scale_r]

  have h7 :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt (fun u =>
          sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext
    intro u hu
    exact h6 u

  have h8 :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u) =
        sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    calc
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) *
                (sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
              exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
                (fun u =>
                  sumN N (fun j => Phi s j * Phi u j) * c_w u)).symm
      _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
              apply sumN_ext
              intro u hu
              unfold gram_from_Phi
              ring

  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [h1]
    _ = inv_sN * sumN N (fun j =>
            inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
            rw [h2]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
            rw [h3]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
            ring
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
            rw [h4]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [h5]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
            rw [h7]
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            rw [h8]

end V0253Cert
end
