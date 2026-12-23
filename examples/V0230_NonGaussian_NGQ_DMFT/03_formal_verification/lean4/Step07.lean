import DMFTFoundations

noncomputable section

namespace V0230Cert

open DMFTFoundations

theorem v0230_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w : Vec) :
    inv_sN * sumN N (fun j =>
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = sumN S_cnt (fun u =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_inside (j : ℕ) :
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
        = sumN S_cnt (fun u => inv_sN * ((Phi u j * c_w u) * Phi s j)) := by
    rw [mul_assoc]
    rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
    rw [← sumN_scale_l S_cnt inv_sN (fun u => (Phi u j * c_w u) * Phi s j)]
  have h1 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => inv_sN * ((Phi u j * c_w u) * Phi s j))) :=
    sumN_ext N _ _ (fun j _ => h_inside j)
  have h2 :
      sumN N (fun j =>
          sumN S_cnt (fun u => inv_sN * ((Phi u j * c_w u) * Phi s j)))
        = sumN S_cnt (fun u =>
            sumN N (fun j => inv_sN * ((Phi u j * c_w u) * Phi s j))) :=
    sumN_comm N S_cnt (fun j u => inv_sN * ((Phi u j * c_w u) * Phi s j))
  have h_term (u : ℕ) :
      sumN N (fun j => inv_sN * ((Phi u j * c_w u) * Phi s j))
        = inv_sN * (sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    rw [sumN_scale_l N inv_sN (fun j => (Phi u j * c_w u) * Phi s j)]
    congr 1
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
        apply sumN_ext
        intro j _
        ring
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
        rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
  have h3 :
      sumN S_cnt (fun u =>
          sumN N (fun j => inv_sN * ((Phi u j * c_w u) * Phi s j)))
        = sumN S_cnt (fun u =>
            inv_sN * (sumN N (fun j => Phi s j * Phi u j) * c_w u)) :=
    sumN_ext S_cnt _ _ (fun u _ => h_term u)
  calc
    inv_sN * sumN N (fun j =>
        (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => inv_sN * ((Phi u j * c_w u) * Phi s j))) := by
          rw [h1]
    _ = inv_sN * sumN S_cnt (fun u =>
          sumN N (fun j => inv_sN * ((Phi u j * c_w u) * Phi s j))) := by
          rw [h2]
    _ = inv_sN * sumN S_cnt (fun u =>
          inv_sN * (sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
          rw [h3]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u =>
          sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
          rw [sumN_scale_l S_cnt inv_sN
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
          sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          ring
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u _
          unfold gram_from_Phi
          ring

end V0230Cert
