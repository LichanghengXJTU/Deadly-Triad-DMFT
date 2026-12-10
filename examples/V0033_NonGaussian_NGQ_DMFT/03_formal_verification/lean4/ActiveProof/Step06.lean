import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step06_weighted_macro_split
    (N B : ℕ) (Q Qinv : Mat) (X Lam : ℕ → Vec) (H U : Vec) (Xhat : ℕ → Vec)
    (hLam : ∀ b j, Lam b j = sumN N (fun k => Q j k * X b k))
    (hInv : ∀ b j, sumN N (fun k => Qinv j k * Lam b k) = X b j) :
    sumN B (fun b =>
      -(1 / 2) * dot N (Lam b) (fun j => sumN N (fun k => Qinv j k * Lam b k))
      + dot N (Lam b) (X b)
      + (-(dot N H (X b)) + dot N U (Xhat b)))
    =
    sumN B (fun b =>
      (1 / 2) * dot N (X b) (fun j => sumN N (fun k => Q j k * X b k))
      - dot N H (X b) + dot N U (Xhat b)) := by
  apply sumN_ext
  intro b hb
  dsimp only
  have hinv_dot :
      dot N (Lam b) (fun j => sumN N (fun k => Qinv j k * Lam b k))
        = dot N (Lam b) (X b) := by
    unfold dot
    apply sumN_ext
    intro i hi
    show Lam b i * sumN N (fun k => Qinv i k * Lam b k) = Lam b i * X b i
    rw [hInv b i]
  have hlam_dot :
      dot N (X b) (fun j => sumN N (fun k => Q j k * X b k))
        = dot N (X b) (Lam b) := by
    unfold dot
    apply sumN_ext
    intro i hi
    show X b i * sumN N (fun k => Q i k * X b k) = X b i * Lam b i
    rw [hLam b i]
  have hdot_comm : ∀ u v : Vec, dot N u v = dot N v u := by
    intro u v
    unfold dot
    apply sumN_ext
    intro i hi
    show u i * v i = v i * u i
    ring
  have hcomm : dot N (X b) (Lam b) = dot N (Lam b) (X b) := hdot_comm (X b) (Lam b)
  rw [hinv_dot, hlam_dot, hcomm]
  linarith

end V0033Cert

end
