module

public import C1cLB.FastOps
public import C1cLB.LagData3
public import C1cLB.LagData4

@[expose] public section

namespace C1cLB

theorem lag_vca_27_ok : checkLagCellVcaFast cellUL_27 cellUR_27 cellG_27 = true := by decide +kernel
theorem lag_step_27_ok : pEq cellG_28 (pAdd cellG_27 (deltaContribH cellD_27)) = true := by decide +kernel
theorem lag_vca_28_ok : checkLagCellVcaFast cellUL_28 cellUR_28 cellG_28 = true := by decide +kernel
theorem lag_step_28_ok : pEq cellG_29 (pAdd cellG_28 (deltaContribH cellD_28)) = true := by decide +kernel
theorem lag_vca_29_ok : checkLagCellVcaFast cellUL_29 cellUR_29 cellG_29 = true := by decide +kernel
theorem lag_step_29_ok : pEq cellG_30 (pAdd cellG_29 (deltaContribH cellD_29)) = true := by decide +kernel
theorem lag_vca_30_ok : checkLagCellVcaFast cellUL_30 cellUR_30 cellG_30 = true := by decide +kernel
theorem lag_step_30_ok : pEq cellG_31 (pAdd cellG_30 (deltaContribH cellD_30)) = true := by decide +kernel
theorem lag_vca_31_ok : checkLagCellVcaFast cellUL_31 cellUR_31 cellG_31 = true := by decide +kernel
theorem lag_step_31_ok : pEq cellG_32 (pAdd cellG_31 (deltaContribH cellD_31)) = true := by decide +kernel
theorem lag_vca_32_ok : checkLagCellVcaFast cellUL_32 cellUR_32 cellG_32 = true := by decide +kernel
theorem lag_step_32_ok : pEq cellG_33 (pAdd cellG_32 (deltaContribH cellD_32)) = true := by decide +kernel
theorem lag_vca_33_ok : checkLagCellVcaFast cellUL_33 cellUR_33 cellG_33 = true := by decide +kernel
theorem lag_step_33_ok : pEq cellG_34 (pAdd cellG_33 (deltaContribH cellD_33)) = true := by decide +kernel
theorem lag_vca_34_ok : checkLagCellVcaFast cellUL_34 cellUR_34 cellG_34 = true := by decide +kernel
theorem lag_step_34_ok : pEq cellG_35 (pAdd cellG_34 (deltaContribH cellD_34)) = true := by decide +kernel
theorem lag_vca_35_ok : checkLagCellVcaFast cellUL_35 cellUR_35 cellG_35 = true := by decide +kernel
theorem lag_step_35_ok : pEq cellG_36 (pAdd cellG_35 (deltaContribH cellD_35)) = true := by decide +kernel

end C1cLB
