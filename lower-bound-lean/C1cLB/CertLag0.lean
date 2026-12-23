module

public import C1cLB.FastOps
public import C1cLB.LagData0
public import C1cLB.LagData1

@[expose] public section

namespace C1cLB

theorem lag_vca_0_ok : checkLagCellVcaFast cellUL_0 cellUR_0 cellG_0 = true := by decide +kernel
theorem lag_step_0_ok : pEq cellG_1 (pAdd cellG_0 (deltaContribH cellD_0)) = true := by decide +kernel
theorem lag_vca_1_ok : checkLagCellVcaFast cellUL_1 cellUR_1 cellG_1 = true := by decide +kernel
theorem lag_step_1_ok : pEq cellG_2 (pAdd cellG_1 (deltaContribH cellD_1)) = true := by decide +kernel
theorem lag_vca_2_ok : checkLagCellVcaFast cellUL_2 cellUR_2 cellG_2 = true := by decide +kernel
theorem lag_step_2_ok : pEq cellG_3 (pAdd cellG_2 (deltaContribH cellD_2)) = true := by decide +kernel
theorem lag_vca_3_ok : checkLagCellVcaFast cellUL_3 cellUR_3 cellG_3 = true := by decide +kernel
theorem lag_step_3_ok : pEq cellG_4 (pAdd cellG_3 (deltaContribH cellD_3)) = true := by decide +kernel
theorem lag_vca_4_ok : checkLagCellVcaFast cellUL_4 cellUR_4 cellG_4 = true := by decide +kernel
theorem lag_step_4_ok : pEq cellG_5 (pAdd cellG_4 (deltaContribH cellD_4)) = true := by decide +kernel
theorem lag_vca_5_ok : checkLagCellVcaFast cellUL_5 cellUR_5 cellG_5 = true := by decide +kernel
theorem lag_step_5_ok : pEq cellG_6 (pAdd cellG_5 (deltaContribH cellD_5)) = true := by decide +kernel
theorem lag_vca_6_ok : checkLagCellVcaFast cellUL_6 cellUR_6 cellG_6 = true := by decide +kernel
theorem lag_step_6_ok : pEq cellG_7 (pAdd cellG_6 (deltaContribH cellD_6)) = true := by decide +kernel
theorem lag_vca_7_ok : checkLagCellVcaFast cellUL_7 cellUR_7 cellG_7 = true := by decide +kernel
theorem lag_step_7_ok : pEq cellG_8 (pAdd cellG_7 (deltaContribH cellD_7)) = true := by decide +kernel
theorem lag_vca_8_ok : checkLagCellVcaFast cellUL_8 cellUR_8 cellG_8 = true := by decide +kernel
theorem lag_step_8_ok : pEq cellG_9 (pAdd cellG_8 (deltaContribH cellD_8)) = true := by decide +kernel

end C1cLB
