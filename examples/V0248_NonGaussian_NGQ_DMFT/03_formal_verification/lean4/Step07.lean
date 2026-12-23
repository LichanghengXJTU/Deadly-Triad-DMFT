import DMFTFoundations

noncomputable section

namespace V0248Cert

open DMFTFoundations

theorem v0248_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hspan : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u))
    (s : ℕ) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hA :
      inv_sN * sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := by
    exact (sumN_scale_l N inv_sN (fun j => w_vec j * Phi s j)).symm
  have hpoint :
      ∀ j, j < N →
        inv_sN * (w_vec j * Phi s j) =
          sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
    intro j hj
    rw [hspan j hj]
    calc
      inv_sN * ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = (inv_sN * inv_sN) *
              (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
            ring
      _ = (inv_sN * inv_sN) *
            (sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
            rw [← sumN_scale_r S_cnt (Phi s j)
              (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j)) := by
            rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => (Phi u j * c_w u) * Phi s j)]
      _ = sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
            apply sumN_ext
            intro u hu
            ring
  have hB :
      sumN N (fun j => inv_sN * (w_vec j * Phi s j)) =
        sumN N (fun j =>
          sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := by
    apply sumN_ext
    intro j hj
    exact hpoint j hj
  have hC :
      sumN S_cnt (fun u =>
          sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) =
        sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    apply sumN_ext
    intro u hu
    have hu0 :
        sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) =
          sumN N (fun j =>
            (inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u := by
      exact sumN_scale_r N (c_w u)
        (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))
    calc
      sumN N (fun j =>
          ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
          = sumN N (fun j =>
              (inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u := hu0
      _ = ((inv_sN * inv_sN) *
              sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
            rw [sumN_scale_l N (inv_sN * inv_sN)
              (fun j => Phi s j * Phi u j)]
      _ = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
            rfl
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (w_vec j * Phi s j)) := hA
    _ = sumN N (fun j =>
          sumN S_cnt (fun u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := hB
    _ = sumN S_cnt (fun u =>
          sumN N (fun j =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)) := by
          exact sumN_comm N S_cnt (fun j u =>
            ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u)
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hC

end V0248Cert
