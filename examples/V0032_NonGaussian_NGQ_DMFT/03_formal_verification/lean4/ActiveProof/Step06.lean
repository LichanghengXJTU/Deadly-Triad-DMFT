import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

private def s06_vsub (x y : Vec) : Vec :=
  fun i => x i - y i

private def s06_vsum (B : ℕ) (X : ℕ → Vec) : Vec :=
  fun i => sumN B (fun b => X b i)

private def s06_matVec (N : ℕ) (Q : Mat) (x : Vec) : Vec :=
  fun i => sumN N (fun j => Q i j * x j)

private def s06_bilin (N : ℕ) (Q : Mat) (x y : Vec) : ℝ :=
  dot N x (s06_matVec N Q y)

private def s06_qform (N : ℕ) (Q : Mat) (x : Vec) : ℝ :=
  s06_bilin N Q x x

private def s06_diag (B N : ℕ) (Q : Mat) (X : ℕ → Vec) : ℝ :=
  sumN B (fun b => s06_qform N Q (X b))

private def s06_qhat (B : ℕ) (X : ℕ → Vec) (i j : ℕ) : ℝ :=
  (sumN B (fun b => X b i * X b j)) / (B : ℝ)

private def s06_constraint (B N : ℕ) (X : ℕ → Vec) (Q Lam : Mat) : ℝ :=
  sumN N (fun i => sumN N (fun j => Lam j i * (s06_qhat B X i j - Q i j)))

private def s06_trajTerm (B N : ℕ) (Q : Mat) (X : ℕ → Vec)
    (G : ℕ → ℝ) (w : ℝ) (b : ℕ) : ℝ :=
  G b - w * s06_bilin N Q (X b) (s06_vsub (s06_vsum B X) (X b))

private lemma s06_matVec_sub (N : ℕ) (Q : Mat) (x y : Vec) :
    s06_matVec N Q (s06_vsub x y)
      = s06_vsub (s06_matVec N Q x) (s06_matVec N Q y) := by
  funext i
  unfold s06_matVec s06_vsub
  rw [← sumN_minus]
  apply sumN_ext
  intro j hj
  ring

private lemma s06_dot_sub (N : ℕ) (u v1 v2 : Vec) :
    dot N u (s06_vsub v1 v2) = dot N u v1 - dot N u v2 := by
  unfold dot s06_vsub
  rw [← sumN_minus]
  apply sumN_ext
  intro j hj
  ring

private lemma s06_bilin_sub_right (N : ℕ) (Q : Mat) (x y1 y2 : Vec) :
    s06_bilin N Q x (s06_vsub y1 y2)
      = s06_bilin N Q x y1 - s06_bilin N Q x y2 := by
  unfold s06_bilin
  rw [s06_matVec_sub]
  exact s06_dot_sub N x (s06_matVec N Q y1) (s06_matVec N Q y2)

private lemma s06_sum_bilin_left
    (B N : ℕ) (Q : Mat) (X : ℕ → Vec) (y : Vec) :
    sumN B (fun b => s06_bilin N Q (X b) y)
      = s06_bilin N Q (s06_vsum B X) y := by
  unfold s06_bilin s06_vsum dot
  rw [sumN_comm B N (fun b i => X b i * s06_matVec N Q y i)]
  apply sumN_ext
  intro i hi
  exact sumN_scale_r B (s06_matVec N Q y i) (fun b => X b i)

private lemma s06_sum_correction
    (B N : ℕ) (Q : Mat) (X : ℕ → Vec) :
    sumN B (fun b => s06_bilin N Q (X b) (s06_vsub (s06_vsum B X) (X b)))
      = s06_qform N Q (s06_vsum B X) - s06_diag B N Q X := by
  have hterm : ∀ b : ℕ,
      s06_bilin N Q (X b) (s06_vsub (s06_vsum B X) (X b))
        = s06_bilin N Q (X b) (s06_vsum B X) - s06_qform N Q (X b) := by
    intro b
    have h := s06_bilin_sub_right N Q (X b) (s06_vsum B X) (X b)
    simpa [s06_qform] using h
  calc
    sumN B (fun b => s06_bilin N Q (X b) (s06_vsub (s06_vsum B X) (X b)))
        = sumN B (fun b => s06_bilin N Q (X b) (s06_vsum B X) - s06_qform N Q (X b)) := by
          apply sumN_ext
          intro b hb
          exact hterm b
    _ = sumN B (fun b => s06_bilin N Q (X b) (s06_vsum B X))
          - sumN B (fun b => s06_qform N Q (X b)) := by
          rw [sumN_minus]
    _ = s06_bilin N Q (s06_vsum B X) (s06_vsum B X) - s06_diag B N Q X := by
          rw [s06_sum_bilin_left B N Q X (s06_vsum B X)]
          unfold s06_diag
          rfl
    _ = s06_qform N Q (s06_vsum B X) - s06_diag B N Q X := by
          unfold s06_qform
          rfl

private lemma s06_trajSum_eq
    (B N : ℕ) (Q : Mat) (X : ℕ → Vec) (G : ℕ → ℝ) (w : ℝ) :
    sumN B (fun b => s06_trajTerm B N Q X G w b)
      = sumN B G - w * (s06_qform N Q (s06_vsum B X) - s06_diag B N Q X) := by
  unfold s06_trajTerm
  calc
    sumN B (fun b => G b - w * s06_bilin N Q (X b)
        (s06_vsub (s06_vsum B X) (X b)))
        = sumN B G - sumN B (fun b => w * s06_bilin N Q (X b)
            (s06_vsub (s06_vsum B X) (X b))) := by
          rw [sumN_minus]
    _ = sumN B G - w * sumN B (fun b => s06_bilin N Q (X b)
            (s06_vsub (s06_vsum B X) (X b))) := by
          rw [sumN_scale_l]
    _ = sumN B G - w * (s06_qform N Q (s06_vsum B X) - s06_diag B N Q X) := by
          rw [s06_sum_correction B N Q X]

private lemma s06_three_part_split_general
    (B N : ℕ) (X : ℕ → Vec) (Q : Mat) (G : ℕ → ℝ) (w C : ℝ) :
    (w * s06_qform N Q (s06_vsum B X) + C)
      + (-(w * s06_diag B N Q X) - C)
      + sumN B (fun b => s06_trajTerm B N Q X G w b)
    = sumN B G := by
  rw [s06_trajSum_eq B N Q X G w]
  ring

theorem v0032_ngq_step06_weighted_macro_split
    (B N : ℕ) (X : ℕ → Vec) (Q Lam : Mat) (G : ℕ → ℝ) :
    ((1 / (2 * (B : ℝ))) * s06_qform N Q (s06_vsum B X)
        + s06_constraint B N X Q Lam)
      + (-((1 / (2 * (B : ℝ))) * s06_diag B N Q X)
        - s06_constraint B N X Q Lam)
      + sumN B (fun b => s06_trajTerm B N Q X G (1 / (2 * (B : ℝ))) b)
    = sumN B G := by
  exact s06_three_part_split_general B N X Q G (1 / (2 * (B : ℝ)))
    (s06_constraint B N X Q Lam)

end V0032Cert
