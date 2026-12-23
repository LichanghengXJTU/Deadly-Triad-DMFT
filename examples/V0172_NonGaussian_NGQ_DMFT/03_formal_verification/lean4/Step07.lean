import DMFTFoundations

noncomputable section

namespace V0172Cert

open DMFTFoundations

theorem v0172_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat)
    (s : ℕ) (c_w w_vec : Vec)
    (hw : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw_sum :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N
            (fun j =>
              (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have hscale :
      sumN N
          (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN *
            sumN N
              (fun j =>
                sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    calc
      sumN N
          (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N
              (fun j =>
                inv_sN *
                  (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN *
            sumN N
              (fun j =>
                sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              exact sumN_scale_l N inv_sN
                (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
  have hX :
      sumN N
          (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
        = sumN S_cnt
            (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    calc
      sumN N
          (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
          = sumN N
              (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              exact (sumN_scale_r S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)).symm
      _ = sumN S_cnt
            (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
              exact sumN_comm N S_cnt
                (fun j u => (Phi u j * c_w u) * Phi s j)
  have hInner :
      ∀ u : ℕ,
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
              exact sumN_scale_l N (c_w u)
                (fun j => Phi s j * Phi u j)
  have hCommon :
      sumN S_cnt
          (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u hu
    exact hInner u
  have hR :
      sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt
              (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    calc
      sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt
              (fun u =>
                (inv_sN * inv_sN) *
                  (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
              apply sumN_ext
              intro u hu
              unfold gram_from_Phi
              ring
      _ = (inv_sN * inv_sN) *
            sumN S_cnt
              (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
              exact sumN_scale_l S_cnt (inv_sN * inv_sN)
                (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN *
            sumN N
              (fun j =>
                (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [hw_sum]
    _ = inv_sN *
          (inv_sN *
            sumN N
              (fun j =>
                sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
            rw [hscale]
    _ = (inv_sN * inv_sN) *
          sumN N
            (fun j =>
              sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
            ring
    _ = (inv_sN * inv_sN) *
          sumN S_cnt
            (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [hX]
    _ = (inv_sN * inv_sN) *
          sumN S_cnt
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
            rw [hCommon]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            exact hR.symm

end V0172Cert
