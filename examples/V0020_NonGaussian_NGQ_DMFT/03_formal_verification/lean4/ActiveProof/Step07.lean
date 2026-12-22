import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (w_vec c_w : Vec)
    (hspan : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hL :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N
            (fun j =>
              (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext N
    intro j hj
    rw [hspan j hj]

  have hpoint : ∀ j, j < N →
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    intro j hj
    ring

  have hinner_scale_r : ∀ j, j < N →
      (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm

  have h1 :
      sumN N
          (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N
            (fun j =>
              inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext N
    intro j hj
    rw [hpoint j hj, hinner_scale_r j hj]

  have h2 :
      sumN N
          (fun j =>
            inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = inv_sN *
            sumN N
              (fun j =>
                sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    rw [sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))]

  have hcomm :
      sumN N
          (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt
            (fun u =>
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)

  have hinner_u : ∀ u,
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
    intro u
    rw [sumN_ext N
      (fun j => (Phi u j * c_w u) * Phi s j)
      (fun j => (Phi s j * Phi u j) * c_w u)
      (fun j hj => by ring)]
    exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)

  have hsum :
      sumN S_cnt
          (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt
            (fun u =>
              sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext S_cnt
    intro u hu
    exact hinner_u u

  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN *
            sumN N
              (fun j =>
                (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) *
                  Phi s j) := by
          rw [hL]
    _ = inv_sN *
          sumN N
            (fun j =>
              inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          rw [h1]
    _ = inv_sN *
          (inv_sN *
            sumN N
              (fun j =>
                sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))) := by
          rw [h2]
    _ = (inv_sN * inv_sN) *
          sumN N
            (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          ring
    _ = (inv_sN * inv_sN) *
          sumN S_cnt
            (fun u =>
              sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [hcomm]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt
            (fun u =>
              sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          rw [hsum]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
          apply sumN_ext S_cnt
          intro u hu
          unfold gram_from_Phi
          ring

end V0020Cert
