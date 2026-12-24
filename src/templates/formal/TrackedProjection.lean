-- A physical row is a column of the normalized feature table. Two rows
-- may refer to different sectors on the same batch and trajectory q.
def trackedCharge (S B : ℕ) (u : Vec) (x g : Mat) (s : ℕ → ℕ → ℕ) (q : ℕ) : ℝ :=
  sumN S fun j => u j * (x q j +
    sumN B (fun b => if s q b = j then g q b else 0))

def trackedOld (S : ℕ) (u : Vec) (x : Mat) (q : ℕ) : ℝ :=
  sumN S fun j => u j * x q j

def trackedDraw (B : ℕ) (u : Vec) (g : Mat) (s : ℕ → ℕ → ℕ) (q : ℕ) : ℝ :=
  sumN B fun b => u (s q b) * g q b

theorem trackedVisit (S i : ℕ) (u : Vec) (h : ℝ) (hi : i < S) :
    sumN S (fun j => u j * (if i = j then h else 0)) = u i * h := by
  rw [sumN_eq_finset_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem trackedProject (S B : ℕ) (u : Vec) (x g : Mat) (s : ℕ → ℕ → ℕ)
    (hs : ∀ q b, b < B → s q b < S) (q : ℕ) :
    trackedCharge S B u x g s q = trackedOld S u x q + trackedDraw B u g s q := by
  unfold trackedCharge trackedOld trackedDraw
  simp only [mul_add, sumN_plus, ← sumN_scale_l]
  rw [sumN_comm S B]
  congr 1
  apply sumN_ext
  exact fun b hb => trackedVisit S (s q b) u (g q b) (hs q b hb)

-- L acts on two old rows. The offsets obey the same two-by-two map.
theorem trackedLinear (S : ℕ) (u : Vec) (x y : Mat) (a b : ℝ) (q : ℕ) :
    trackedOld S u (fun r j => a*x r j + b*y r j) q =
      a*trackedOld S u x q + b*trackedOld S u y q := by
  unfold trackedOld
  rw [← sumN_scale_l, ← sumN_scale_l, ← sumN_plus]
  apply sumN_ext
  intros
  ring

-- x and y are rows after the deterministic map. The marks g and f
-- include their step sizes and the batch divisor. The four centers are
-- the corresponding projected means, with arbitrary common weight w.
theorem trackedCovariance (S B Q : ℕ) (u v w : Vec) (x y g f : Mat)
    (s t : ℕ → ℕ → ℕ) (mx my mg mf : ℝ)
    (hs : ∀ q b, b < B → s q b < S) (ht : ∀ q b, b < B → t q b < S) :
    let X := fun q => trackedOld S u x q - mx
    let Y := fun q => trackedOld S v y q - my
    let G := fun q => trackedDraw B u g s q - mg
    let F := fun q => trackedDraw B v f t q - mf
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q) := by
  dsimp only
  rw [← sumN_plus, ← sumN_plus, ← sumN_plus]
  apply sumN_ext
  intro q _
  rw [trackedProject S B u x g s hs, trackedProject S B v y f t ht]
  ring
