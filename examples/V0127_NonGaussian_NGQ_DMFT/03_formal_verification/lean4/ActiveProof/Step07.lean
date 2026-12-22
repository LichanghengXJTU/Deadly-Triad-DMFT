import DMFTFoundations

noncomputable section

namespace V0127Cert

open DMFTFoundations

theorem v0127_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have hstep1 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    ring
  have hscale :
      sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j))
        = inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) :=
    sumN_scale_l N inv_sN (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
  have hA :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    calc
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
          = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              rw [hw1]
      _ = inv_sN * sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
              rw [hstep1]
      _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
              rw [hscale]
      _ = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              ring
  have h2 :
      sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
  have h3 :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) :=
    sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hinner : ∀ u,
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = c_w u * sumN N (fun j => Phi s j * Phi u j) :=
              sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := hA
    _ = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              rw [h2]
    _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
              rw [h3]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
          apply sumN_ext
          intro u hu
          rw [hinner u]
          unfold gram_from_Phi
          ring

end V0127Cert
