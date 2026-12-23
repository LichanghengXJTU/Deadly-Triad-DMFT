import DMFTFoundations

noncomputable section

namespace V0258Cert

open DMFTFoundations

theorem v0258_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (h_w : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_w_sum :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  rw [h_w_sum]
  have h_inner :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u =>
            inv_sN * ((Phi u j * c_w u) * Phi s j))) := by
    apply sumN_ext
    intro j hj
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN *
              ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              ring
      _ = inv_sN *
              (sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              rw [sumN_scale_r S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u =>
              inv_sN * ((Phi u j * c_w u) * Phi s j)) := by
              exact (sumN_scale_l S_cnt inv_sN
                (fun u => (Phi u j * c_w u) * Phi s j)).symm
  rw [h_inner]
  have h_scale_outer :
      inv_sN * sumN N (fun j =>
          sumN S_cnt (fun u =>
            inv_sN * ((Phi u j * c_w u) * Phi s j))) =
        sumN N (fun j =>
          inv_sN * sumN S_cnt (fun u =>
            inv_sN * ((Phi u j * c_w u) * Phi s j))) := by
    exact (sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u =>
        inv_sN * ((Phi u j * c_w u) * Phi s j)))).symm
  rw [h_scale_outer]
  have h_e2 :
      sumN N (fun j =>
          inv_sN * sumN S_cnt (fun u =>
            inv_sN * ((Phi u j * c_w u) * Phi s j))) =
        sumN N (fun j =>
          sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))) := by
    apply sumN_ext
    intro j hj
    calc
      inv_sN * sumN S_cnt (fun u =>
          inv_sN * ((Phi u j * c_w u) * Phi s j))
          = sumN S_cnt (fun u =>
              inv_sN * (inv_sN *
                ((Phi u j * c_w u) * Phi s j))) := by
              exact (sumN_scale_l S_cnt inv_sN
                (fun u => inv_sN *
                  ((Phi u j * c_w u) * Phi s j))).symm
      _ = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) *
              ((Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro u hu
              ring
  rw [h_e2]
  rw [sumN_comm N S_cnt
    (fun j u =>
      (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))]
  apply sumN_ext
  intro u hu
  calc
    sumN N (fun j =>
        (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))
        = (inv_sN * inv_sN) *
            sumN N (fun j => (Phi u j * c_w u) * Phi s j) := by
            exact sumN_scale_l N (inv_sN * inv_sN)
              (fun j => (Phi u j * c_w u) * Phi s j)
    _ = (inv_sN * inv_sN) *
          (sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          have h_inner_u :
              sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
                sumN N (fun j => Phi s j * Phi u j) * c_w u := by
            calc
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)
                  = sumN N (fun j =>
                      (Phi s j * Phi u j) * c_w u) := by
                      apply sumN_ext
                      intro j hj
                      ring
              _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
                      exact sumN_scale_r N (c_w u)
                        (fun j => Phi s j * Phi u j)
          rw [h_inner_u]
    _ = (inv_sN * inv_sN *
          sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
          ring
    _ = gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
          unfold gram_from_Phi
          ring

end V0258Cert
