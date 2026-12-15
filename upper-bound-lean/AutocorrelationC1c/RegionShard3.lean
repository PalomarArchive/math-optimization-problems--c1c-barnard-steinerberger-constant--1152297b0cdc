module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_3 : verifyRegionPhi 3 = true := by decide

theorem regionGLo_3_0 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 0 = true := by decide
theorem regionGLo_3_1 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 64 = true := by decide
theorem regionGLo_3_2 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 128 = true := by decide
theorem regionGLo_3_3 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 192 = true := by decide
theorem regionGLo_3_4 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 256 = true := by decide
theorem regionGLo_3_5 : verifyRegionGChunk 3 (dualRegions[3]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_3 : verifyRegionGAll 3 (dualRegions[3]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_3_0, regionGLo_3_1, regionGLo_3_2, regionGLo_3_3, regionGLo_3_4, regionGLo_3_5]

theorem regionGHi_3_0 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 0 = true := by decide
theorem regionGHi_3_1 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 64 = true := by decide
theorem regionGHi_3_2 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 128 = true := by decide
theorem regionGHi_3_3 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 192 = true := by decide
theorem regionGHi_3_4 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 256 = true := by decide
theorem regionGHi_3_5 : verifyRegionGChunk 3 (dualRegions[3]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_3 : verifyRegionGAll 3 (dualRegions[3]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_3_0, regionGHi_3_1, regionGHi_3_2, regionGHi_3_3, regionGHi_3_4, regionGHi_3_5]

end AutocorrelationC1c
