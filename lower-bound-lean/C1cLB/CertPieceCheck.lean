module

public import C1cLB.JumpCheck

@[expose] public section

namespace C1cLB

theorem pieces_ordered_ok : checkPiecesOrdered = true := by decide +kernel

theorem all_pieces_vca_ok : checkAllPiecesVca = true := by decide +kernel

theorem mass_ineq_ok : checkMassIneq = true := by decide +kernel

theorem break_pts_sorted_ok : checkBreakPtsSorted = true := by decide +kernel

theorem pieces_len_ok : checkPiecesLen = true := by decide +kernel

theorem lag_deltas_sorted_ok : checkAllLagDeltasSorted = true := by decide +kernel

theorem jump_deriv_len_ok : checkJumpDerivLen = true := by decide +kernel

end C1cLB
