import ThreeColourProofs.PaletteRamsey

namespace GPalette

def B (n y : ℕ) : ℕ := 10*y + ramsey (n-1) n (y+2+3*(n-2-1))

theorem B_gt {n y : ℕ} (hy : 0 < y) : y < B n y := by
  unfold B
  omega

end GPalette
