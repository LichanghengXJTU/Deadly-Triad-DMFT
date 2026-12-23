import DMFTFoundations

noncomputable section

namespace V0166Cert

open DMFTFoundations

theorem v0166_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (w_vec c_w : Vec) (Phi : Mat)
    (hrep : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hrep j]
  have hinnerj :
      sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j) =
        sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have h2 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) =
        inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j * Phi s j)) := by
    calc
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
          = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
            apply sumN_ext
            intro j hj
            ring
      _ = inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j) := by
            rw [sumN_scale_l N inv_sN
              (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)]
      _ = inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j * Phi s j)) := by
            rw [hinnerj]
  have hinner_u : ∀ u : ℕ,
      sumN N (fun j => Phi s j * Phi u j) * c_w u =
        sumN N (fun j => c_w u * Phi u j * Phi s j) := by
    intro u
    rw [← sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    apply sumN_ext
    intro j hj
    ring
  have hpoint : ∀ u : ℕ,
      ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u =
        (inv_sN * inv_sN) * sumN N (fun j => c_w u * Phi u j * Phi s j) := by
    intro u
    calc
      ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u
          = (inv_sN * inv_sN) * (sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
            ring
      _ = (inv_sN * inv_sN) * sumN N (fun j => c_w u * Phi u j * Phi s j) := by
            rw [hinner_u u]
  have hR :
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) =
        (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j => c_w u * Phi u j * Phi s j)) := by
    calc
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt
              (fun u => ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
            apply sumN_ext
            intro u hu
            rfl
      _ = sumN S_cnt
            (fun u => (inv_sN * inv_sN) * sumN N (fun j => c_w u * Phi u j * Phi s j)) := by
            apply sumN_ext
            intro u hu
            exact hpoint u
      _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => c_w u * Phi u j * Phi s j)) := by
            rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => c_w u * Phi u j * Phi s j))]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN *
            sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
          rw [h1]
    _ = inv_sN *
          (inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j * Phi s j))) := by
          rw [h2]
    _ = (inv_sN * inv_sN) *
          sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j * Phi s j)) := by
          ring
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j => c_w u * Phi u j * Phi s j)) := by
          rw [sumN_comm N S_cnt
            (fun j u => c_w u * Phi u j * Phi s j)]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          exact hR.symm

end V0166Cert
