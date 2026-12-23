module

public import C1cLB.FastOps
public import C1cLB.LagData4
public import C1cLB.LagData5

@[expose] public section

namespace C1cLB

theorem lag_vca_36_ok : checkLagCellVcaFast cellUL_36 cellUR_36 cellG_36 = true := by decide +kernel
theorem lag_step_36_ok : pEq cellG_37 (pAdd cellG_36 (deltaContribH cellD_36)) = true := by decide +kernel
theorem lag_vca_37_ok : checkLagCellVcaFast cellUL_37 cellUR_37 cellG_37 = true := by decide +kernel
theorem lag_step_37_ok : pEq cellG_38 (pAdd cellG_37 (deltaContribH cellD_37)) = true := by decide +kernel
theorem lag_vca_38_ok : checkLagCellVcaFast cellUL_38 cellUR_38 cellG_38 = true := by decide +kernel
theorem lag_step_38_ok : pEq cellG_39 (pAdd cellG_38 (deltaContribH cellD_38)) = true := by decide +kernel
theorem lag_vca_39_ok : checkLagCellVcaFast cellUL_39 cellUR_39 cellG_39 = true := by decide +kernel
theorem lag_step_39_ok : pEq cellG_40 (pAdd cellG_39 (deltaContribH cellD_39)) = true := by decide +kernel
theorem lag_vca_40_ok : checkLagCellVcaFast cellUL_40 cellUR_40 cellG_40 = true := by decide +kernel
theorem lag_step_40_ok : pEq cellG_41 (pAdd cellG_40 (deltaContribH cellD_40)) = true := by decide +kernel
theorem lag_vca_41_ok : checkLagCellVcaFast cellUL_41 cellUR_41 cellG_41 = true := by decide +kernel
theorem lag_step_41_ok : pEq cellG_42 (pAdd cellG_41 (deltaContribH cellD_41)) = true := by decide +kernel
theorem lag_vca_42_ok : checkLagCellVcaFast cellUL_42 cellUR_42 cellG_42 = true := by decide +kernel
theorem lag_step_42_ok : pEq cellG_43 (pAdd cellG_42 (deltaContribH cellD_42)) = true := by decide +kernel
theorem lag_vca_43_ok : checkLagCellVcaFast cellUL_43 cellUR_43 cellG_43 = true := by decide +kernel
theorem lag_step_43_ok : pEq cellG_44 (pAdd cellG_43 (deltaContribH cellD_43)) = true := by decide +kernel
theorem lag_vca_44_ok : checkLagCellVcaFast cellUL_44 cellUR_44 cellG_44 = true := by decide +kernel
theorem lag_step_44_ok : pEq cellG_45 (pAdd cellG_44 (deltaContribH cellD_44)) = true := by decide +kernel

end C1cLB
